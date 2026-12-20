import Proofs.QuicStreamFrameGate

namespace Quic.StreamFrame.Registered.Geometry

open Quic.Baseline
open Quic.Put24.Contract (Profile Load Access)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.StreamFree.Registered (subinside submem)
open MayElicit.Resources

variable {p : Profile} {b : Buffers} {ring : Load p} {v : Address}

private theorem slotFit (g : Geometry p b) (off : Nat) (fit : off + 8 ≤ 128) :
    (localPtr p b off).toNat = (b.fp p).toNat + (bodyStart p + off) :=
  offset_nat g.frameValid (w := 8) (by
    cases p <;> simp only [bodyStart,frame] <;> omega) (by decide)

theorem gateMutable (g : Geometry p b) {a : Area} (mutable : mutableArea a = true)
    (hit : (gateRegion p b ring a).Contains v) : (b.stack p).Contains v := by
  cases a <;> try contradiction
  · exact submem gateStack hit
  · exact submem (g.localInside (off := 120) (n := 8) (by decide) (by decide)) hit

theorem gateSeparate (g : Geometry p b) (code : GateText p b ring)
    {a c : Area} (mutable : mutableArea a = true) (different : a ≠ c) :
    (gateRegion p b ring a).Disjoint (gateRegion p b ring c) := by
  intro x hit other
  have stack := g.gateMutable mutable hit
  cases c
  · exact code.protectedStack .gate (by simp) _ stack other
  · exact code.protectedStack .ring (by simp) _ stack other
  · cases a <;> try contradiction
    change (Region.mk (localPtr p b 120) 8).Contains x at hit
    change (Region.mk (b.stackBase p) (64+p.stack)).Contains x at other
    have lo := slotFit g 120 (by decide)
    have hi := g.child_nat
    have fp := g.fp_nat
    have bound := g.below
    simp only [Region.Contains,writable,depth] at *
    omega
  · exact g.separateReads _ (by simp [Buffers.exclusive]) b.state (by simp [Buffers.inputs])
      _ stack (submem g.connRange other)
  · exact (List.pairwise_cons.mp g.apart).1 _ (by simp) _ (submem g.packetRange other) stack
  · exact g.separateReads _ (by simp [Buffers.exclusive]) b.args (by simp [Buffers.inputs])
      _ stack (submem g.spaceRange other)
  · change (Region.mk (localPtr p b 112) 8).Contains x at other
    have arg := slotFit g 112 (by decide)
    cases a <;> try contradiction
    · change (Region.mk (b.stackBase p) (64+p.stack)).Contains x at hit
      have hi := g.child_nat
      have fp := g.fp_nat
      have bound := g.below
      simp only [Region.Contains,writable,depth] at *
      omega
    · change (Region.mk (localPtr p b 120) 8).Contains x at hit
      have out := slotFit g 120 (by decide)
      simp only [Region.Contains] at hit other
      omega
  · cases a <;> try contradiction
    change (Region.mk (b.stackBase p) (64+p.stack)).Contains x at hit
    change (Region.mk (localPtr p b 120) 8).Contains x at other
    have out := slotFit g 120 (by decide)
    have hi := g.child_nat
    have fp := g.fp_nat
    have bound := g.below
    simp only [Region.Contains,writable,depth] at *
    omega

theorem gateLease (g : Geometry p b) (code : GateText p b ring)
    {grant : Access → Address → Prop} (auth : GatePermissions p b ring grant) :
    Lease p (gateKey p b ring) grant := by
  refine ⟨g.gateValid code,fun a h d => g.gateAligned a h d,?_,?_⟩
  · intro a c diff active
    rcases active with left|right
    · exact g.gateSeparate code left diff
    · exact fun x u t => g.gateSeparate code right (Ne.symm diff) x t u
  · intro a mode allowed i hi _
    have live : (gateRegion p b ring a).Contains
        ((gateKey p b ring).base a + BitVec.ofNat 64 i) :=
      offset_in (g.gateValid code a) (a := (gateKey p b ring).base a) (w := size p a)
        ⟨Nat.le_refl _,Nat.le_refl _⟩ hi
    cases mode
    · cases a <;> try contradiction
      · exact auth.fetch .gate (by simp) _ live
      · exact auth.fetch .ring (by simp) _ live
    · apply auth.read
      cases a <;> try contradiction
      · exact .inr (.inr (.inr (.inr (submem gateStack live))))
      · exact .inl (submem g.connRange live)
      · exact .inr (.inr (.inr (.inl (submem g.packetRange live))))
      · exact .inr (.inr (.inl (submem g.spaceRange live)))
      · exact .inr (.inr (.inr (.inr (submem
          (g.localInside (off := 112) (n := 8) (by decide) (by decide)) live))))
    · apply auth.write
      cases a <;> try contradiction
      · have fit : inside (b.scratch p) (b.stackBase p) (64 + p.stack) := by
          simp only [inside,Buffers.scratch,writable,depth]
          omega
        exact submem fit live
      · exact submem (g.frameWord (off := bodyStart p + 120) (w := 8)
          (by cases p <;> decide) (by decide)) live

end Quic.StreamFrame.Registered.Geometry
