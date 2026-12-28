"""Check the paper inventory and decide whether this run needs Lean."""

import os
from pathlib import Path
import subprocess
import tomllib


def validate(doc):
    paper = doc["paper"]
    assert "mode" not in paper
    assert "main.tex" in paper["sources"]
    root = Path("paper").resolve()
    for path in paper["sources"] + paper.get("ancillary", []):
        source = root / path
        assert source.resolve().is_relative_to(root) and source.is_file(), path
    for claim in doc.get("claim", []):
        assert claim["result"].strip() and claim["scope"].strip()
        assert claim["status"] in {"prose", "computational", "checked", "conditional"}
        if claim["status"] in {"checked", "conditional"}:
            assert claim["declarations"] and doc["lean"]["module"]
        if claim["status"] == "conditional":
            assert claim["assumptions"]


def declarations(doc):
    return [
        (claim["status"], claim.get("declarations"), claim.get("assumptions"))
        for claim in doc.get("claim", [])
        if claim["status"] in {"checked", "conditional"}
    ]


def proof_changes(before, doc):
    # Compare the whole push, even when its last commit only edits prose.
    # If the old revision is unavailable, verify the current proofs.
    if not before or not before.strip("0"):
        return True
    paths = ["lean/", "verification/*.py", "verification/*.sh"]
    if subprocess.run(["git", "diff", "--quiet", before, "HEAD", "--", *paths]).returncode:
        return True
    old = subprocess.run(["git", "show", before + ":publication.toml"], capture_output=True)
    if old.returncode:
        return True
    try:
        previous = tomllib.loads(old.stdout.decode())
    except (UnicodeError, tomllib.TOMLDecodeError):
        return True
    return previous.get("lean") != doc.get("lean") or declarations(previous) != declarations(doc)


def main():
    with open("publication.toml", "rb") as source:
        doc = tomllib.load(source)
    validate(doc)
    event = os.environ["GITHUB_EVENT_NAME"]
    run_lean = bool(declarations(doc)) and (
        event == "workflow_dispatch"
        or (event == "push" and os.environ["GITHUB_REF"] == "refs/heads/main"
            and proof_changes(os.environ.get("BEFORE"), doc))
    )
    decision = "yes" if run_lean else "no"
    print(f"Run Lean for this {event} event? {decision}")
    with open(os.environ["GITHUB_OUTPUT"], "a") as output:
        print(f"lean={decision}", file=output)


if __name__ == "__main__":
    main()
