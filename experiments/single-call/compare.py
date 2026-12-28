"""Check the aggregate report in a fresh run."""

from pathlib import Path
import math, json, sys


def check(ref, run, path=""):
    if type(ref) != type(run):
        raise ValueError(path + " type mismatch")
    if isinstance(ref, dict):
        if ref.keys() != run.keys():
            raise ValueError(path + " fields differ")
        for key, item in ref.items():
            check(item, run[key], path + "/" + key)
    elif isinstance(ref, float):
        if not math.isclose(ref, run, abs_tol=1e-12, rel_tol=0):
            raise ValueError(path + " differs")
    elif ref != run:
        raise ValueError(path + " differs")


if __name__ == "__main__":
    expected = json.loads(Path(__file__).with_name("expected.json").read_text("utf-8"))
    observed = json.loads(Path(sys.argv[1]).read_text("utf-8"))
    check(expected, observed)
    for key in ("1/4", "3/4"):
        data = observed[key]["storage"]
        print(
            key,
            "saving %.2f%%" % (100 * (1 - data["mixed_bytes"] / data["exact_bytes"])),
        )
    print("All counts, digests and numerical checks match.")
