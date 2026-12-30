# Code and paper licenses

YURI ODAGIRI licenses the original code of this project, including the Lean
formalization and the comparison files, under the [Apache License 2.0](LICENSE).
The paper and its LaTeX source in `paper/` are available under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
Cite [the paper by YURI ODAGIRI](https://doi.org/10.5281/zenodo.25785667)
when reusing the text.

## Included code

The following sources retain their upstream notices and licenses. The linked
directory notes identify the files, original revisions, adaptations and
declarations used in this project.

| Location | Source and changes | License |
| --- | --- | --- |
| [vendor/pcf](vendor/pcf/README.md) | [PCF](https://github.com/tdupu/pcfawd-formalization/tree/92d22a96518a840f6ea3323f407c86798c40e101/library) supplies 106 unmodified files on purity. Its notices include credit for work from mathlib PR 29802 and RegularLocalRings. | [Apache 2.0](vendor/pcf/LICENSE) |
| [vendor/stableadams](vendor/stableadams/README.md) | [AxiomMath, StableAdams](https://github.com/AxiomMath/StableAdams/tree/7c47f828a35db6ba4bb49c7835e50ae1480ba35c) supplies 62 modules on complex points. We adapted 28 for this selection and toolchain. | [Apache 2.0](vendor/stableadams/LICENSE) |
| [vendor/relative](vendor/relative/README.md) | The finite product file adapts [StableAdams](https://github.com/AxiomMath/StableAdams/tree/7c47f828a35db6ba4bb49c7835e50ae1480ba35c). The tensor product file adapts the work of [the Tau Ceti contributors](https://github.com/TauCetiProject/TauCeti/tree/0b489ca4d4c3b3b23a5ae00c01836f9b31f255ba). | [StableAdams, Apache 2.0](vendor/relative/LICENSE-StableAdams) and [Tau Ceti, Apache 2.0](vendor/relative/LICENSE) |
| [vendor/tauceti](vendor/tauceti/README.md) | [The Tau Ceti contributors](https://github.com/TauCetiProject/TauCeti/tree/0b489ca4d4c3b3b23a5ae00c01836f9b31f255ba) provide the monodromy results. We combined extracts from four files and adapted the imports. | [Apache 2.0](vendor/tauceti/LICENSE) |
| [vendor/subspace](vendor/subspace/README.md) | [Ralf Stephan, Subspace-Theorems](https://github.com/rwst/Subspace-Theorems/tree/e345643c2531c6902c38d316c3490f5b55b182cc) supplies 127 modules. We adapted four for compatibility. | [Apache 2.0](vendor/subspace/LICENSE) |
| [vendor/vojta](vendor/vojta/README.md) | [OpenAI, math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) supplies 1,266 modules on the Vojta inequality and related results. We adapted 35 for compatibility. | [Apache 2.0](vendor/vojta/LICENSE) |

The two-segment argument in [RPH/MeridianRegions.lean](RPH/MeridianRegions.lean)
adapts [Mathlib.Analysis.Normed.Module.Connected](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Module/Connected.lean),
which carries the following notice under the
[Apache License 2.0](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/LICENSE).

> Copyright (c) 2023 Sébastien Gouëzel. All rights reserved.
> Released under Apache 2.0 license as described in the file LICENSE.
> Authors: Sébastien Gouëzel

Lake downloads the external dependencies at the revisions in
[lake-manifest.json](lake-manifest.json). Their own licenses apply.
