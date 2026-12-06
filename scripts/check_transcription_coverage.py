#!/usr/bin/env python3
"""Transcription-coverage check.

Runs the transcription-coverage checks (CLAIMS index IDs above
`taxonomy-only` have a registry entry and a semantics.json rule; every
command with a consumer.json interval rule is either dispatched or listed
as a recorded refusal). Delegates to lint_transcription_sources.check_coverage.
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import scripts.lint_transcription_sources as L  # noqa: E402


def main():
    found = L.check_coverage()  # prints each finding as it is made
    if found:
        print("transcription coverage FAILED: %d finding(s)" % len(found))
        return 1
    print("transcription coverage ok")
    return 0


if __name__ == "__main__":
    sys.exit(main())
