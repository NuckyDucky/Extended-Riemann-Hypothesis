# Recovering the root from a radius alone

In [Radial31](Radial31.lean), the decoder takes one real argument. For every real t ≥ 9/5 let

    a(t) = t/sinh t
    x(t) = cosh(t) sin(arccos(−a(t)))
    u(t) = x(t) + i t
    R(t) = exp(−2 arg u(t)).

Theorem angle_decreasing proves strict decrease of the argument on this entire half-line. Indeed x(t)>0 and x(t)/t strictly increases, so arctan(t/x(t)) strictly decreases. Thus radius_increasing makes R invertible on its image. The definition recoverHeight uses Function.invFunOn R on this interval and decode returns u at that recovered height. This is a mathematical inverse defined by choice. Its value outside the image is unspecified.

The theorem decode_radius gives the round trip at every eligible real height. For the actual roots, the lower height estimate and strict order put each level in this interval. The node norm formula identifies R at its height with the norm of the inverse node. In namespace SuperZeta.Radial31 the final statement is

    decode_node (j : ℕ) : decode ‖(node 1 j)⁻¹‖ = upper j.

The index occurs in the verification statement. Neither definition in the decoder queries the sequence of indexed roots. The result assumes the actual pole radius is supplied. It gives no procedure to locate that radius from noisy observations.

[RadialContinuous31](RadialContinuous31.lean) proves curve_continuous, radius_continuous, inverse_continuous and decode_continuous. The radius image is order connected by continuity. The inverse agrees there with the inverse order isomorphism. Continuity is relative to this image, with no claimed uniform error conversion or extension through the limiting radius 1.

## Sources and verification

The comparison lemmas on the real half-line are adapted from the workspace's [stable-port MellinRootPeeling](../../../../../L37/revision-work/stable-ports/lean/SuperZeta/MellinRootPeeling.lean) lines 12–78, file SHA256 DBF37381233159FCF4A202D0A8A7EF387F0F16FA8FD136190C789BC0CFB6F1E1. Night prior located slope_order in the older source. Discovery, history and equivalents used SuperZeta.MellinRootPeeling.angle_order, loaded ID 2578213. The first connection supplies upper_re_pos to read_upper, which is about the indexed decoder. Here the real-parameter positivity and strict order are reproved before applying the restricted inverse.

The gated Lean 4.37 checker passed both modules on the first run. [Check1](Check1.log) gives seven standard-axiom reports. [Cont1](Cont1.log) gives four more, with a letI style suggestion and a deprecation warning for continuous_subtype_val. Both files retain their checked bytes. Run python -B Verify.py Check1.log and python -B VerifyContinuous.py Cont1.log to reproduce [Verified](Verified.json) and [VerifiedContinuous](VerifiedContinuous.json). Verification checks 56 pinned grid library files, the grid source, captures, source and object hashes and ordered dependencies. [ConsumerLibs](ConsumerLibs.json) is for importing RadialContinuous31. Project radial-9e41c2c025 was registered automatically, and [RadialStatus](RadialStatus.json) records the initial matched decoder revision. Shared checker receipts and loaded module states are distinct from a full transitive replay.
