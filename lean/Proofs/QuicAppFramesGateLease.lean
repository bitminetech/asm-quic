import Proofs.QuicAppFramesGate

namespace Quic.AppFrames.Registered.Geometry

open Quic.Baseline
open Quic.Put24.Contract (Profile Load Access)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.StreamFree.Registered (subinside submem)
open MayElicit.Resources

variable {p : Profile} {b : Buffers} {ring : Load p} {v : Address}

theorem gateMutable (g : Geometry p b) {a : Area} (mutable : mutableArea a = true)
    (hit : (gateRegion p b ring a).Contains v) : (b.stack p).Contains v := by
  cases a <;> try contradiction
  · exact submem g.gateStack hit
  · exact submem (g.localInside (off := 56) (n := 8) (by decide) (by decide)) hit

theorem gateSeparate (g : Geometry p b) (code : GateText p b ring)
    {a c : Area} (mutable : mutableArea a = true) (different : a ≠ c) :
    (gateRegion p b ring a).Disjoint (gateRegion p b ring c) := by
  intro x hit other
  have stack := g.gateMutable mutable hit
  have low := g.gateEnd
  have out := g.localFit (off := 56) (by decide)
  have loc : bodyStart p ≤ 112 := by cases p <;> decide
  cases c
  · exact code.protectedStack .gate (by simp) _ stack other
  · exact code.protectedStack .ring (by simp) _ stack other
  · cases a <;> try contradiction
    change (Region.mk (localPtr p b 56) 8).Contains x at hit
    change (Region.mk (gateBase p b) (64+p.stack)).Contains x at other
    simp only [Region.Contains] at hit other
    omega
  · exact (List.pairwise_cons.mp g.apart).1 _ (by simp) _ (submem g.gateConnection other) stack
  · exact (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp) _
      (submem g.packetRange other) stack
  · change (Region.mk (gateSpace p b) 8).Contains x at other
    rcases g.spaceLocation with arg|slot
    · exact g.separateReads _ (by simp [Buffers.exclusive]) b.args (by simp [Buffers.inputs])
        _ stack (submem arg.2 other)
    have atSlot := slot.1
    have start : bodyStart p = 0 := by
      unfold gateSpace at atSlot
      by_cases x86 : p.stack = 8
      · cases p <;> first | rfl | contradiction
      rw [if_neg x86] at atSlot
      have req := Quic.HeapAlloc.Registered.inside_offset g.args (d := 8) (w := 8)
        (by change 8+8 ≤ 32;decide) (by decide)
      have data : b.args.Contains x := by
        rw [gateSpace,if_neg x86] at other
        exact submem req other
      exact False.elim (g.separateReads _ (by simp [Buffers.exclusive]) b.args
        (by simp [Buffers.inputs]) _ stack data)
    cases a <;> try contradiction
    · change (Region.mk (gateBase p b) (64+p.stack)).Contains x at hit
      simp only [Region.Contains] at hit other
      omega
    · change (Region.mk (localPtr p b 56) 8).Contains x at hit
      simp only [Region.Contains] at hit other
      omega
  · change (Region.mk (localPtr p b 48) 8).Contains x at other
    have arg := g.localFit (off := 48) (by decide)
    cases a <;> try contradiction
    · change (Region.mk (gateBase p b) (64+p.stack)).Contains x at hit
      simp only [Region.Contains] at hit other
      omega
    · change (Region.mk (localPtr p b 56) 8).Contains x at hit
      simp only [Region.Contains] at hit other
      omega
  · cases a <;> try contradiction
    change (Region.mk (gateBase p b) (64+p.stack)).Contains x at hit
    change (Region.mk (localPtr p b 56) 8).Contains x at other
    simp only [Region.Contains] at hit other
    omega

theorem gateLease (g : Geometry p b) (code : GateText p b ring) (c : Control)
    {grant : Access → Address → Prop} (auth : GatePermissions p b ring grant) :
    Lease p (gateKey p b ring c) grant := by
  refine ⟨g.gateValid code,fun a h d => g.gateAligned a h d,?_,?_⟩
  · intro a c diff active
    rcases active with left|right
    · exact g.gateSeparate code left diff
    · exact fun x u t => g.gateSeparate code right (Ne.symm diff) x t u
  · intro a mode allowed i hi _
    have live : (gateRegion p b ring a).Contains
        ((gateKey p b ring c).base a + BitVec.ofNat 64 i) :=
      offset_in (g.gateValid code a) (a := (gateKey p b ring c).base a) (w := size p a)
        ⟨Nat.le_refl _,Nat.le_refl _⟩ hi
    cases mode
    · cases a <;> try contradiction
      · exact auth.fetch .gate (by simp) _ live
      · exact auth.fetch .ring (by simp) _ live
    · apply auth.read
      cases a <;> try contradiction
      · exact .inr (.inr (.inr (submem g.gateStack live)))
      · exact .inl (submem g.gateConnection live)
      · exact .inr (.inr (.inl (submem g.packetRange live)))
      · rcases g.spaceLocation with h|h
        · exact .inr (.inl (submem h.2 live))
        · exact .inr (.inr (.inr (submem h.2 live)))
      · exact .inr (.inr (.inr (submem
          (g.localInside (off := 48) (n := 8) (by decide) (by decide)) live)))
    · apply auth.write
      cases a <;> try contradiction
      · exact submem g.gateScratch live
      · exact submem (g.frameWord (off := bodyStart p + 56) (w := 8)
          (by cases p <;> decide) (by decide)) live

end Quic.AppFrames.Registered.Geometry
