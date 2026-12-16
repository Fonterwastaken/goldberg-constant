# R22B — upstream annulus lifting bridge

Adapted the upstream Apache-2.0 ball-lifting theorem to an arbitrary open convex domain, then specialized it to the logarithmic strip of a round annulus. This is a genuine analytic bridge rather than an assumed lift, but it is pending actual compilation. The new source is tested under the upstream Lean v4.33.0 toolchain, not the existing v4.19.0 library. It does not yet identify the deck transformation, establish the trace/width comparison or prove the modular product and Fourier certificates. MRMT and the first variation remain separate obligations.

Attribution: Will (Ziang) Li and Yusheng Luo, *Formalization of Sullivan's No Wandering Domains Theorem in Lean*, arXiv:2609.16027; pinned upstream revision 0a6497b0cc9ed39a6a705bf013449635894b56d0. The source includes the original copyright/license attribution.
