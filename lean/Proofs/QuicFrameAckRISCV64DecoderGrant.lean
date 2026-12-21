import Proofs.QuicFrameAckRISCV64DecoderLease

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView)
open Quic.Baseline (Region Equal)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.TPRead.Registered (readsImage)
open Quic.Lookup (atByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

variable {a : Invocation} {l : Load .linuxRV} {s : RAMMachine} {j : TripleSite} {i : Nat}

theorem decoderWrite (g : Geometry .linuxRV a.b) {v : Address}
    (ok : V3.CanWrite (j.args .linuxRV a.b i) v 8) :
    canWrite a.b v 8 ∧ inside (j.args .linuxRV a.b i).result v 8 := by
  obtain ⟨_,wr,al,hit⟩ := j.store g ok
  exact ⟨⟨by decide,al,wr⟩,hit⟩

theorem decoderRead (g : Geometry .linuxRV a.b) {v : Address} {n : Nat}
    (ok : V3.CanRead .linuxRV (j.args .linuxRV a.b i) v n) :
    canRead a.b v n ∧ (inside a.b.input v n ∨ inside (j.args .linuxRV a.b 0).header v n) := by
  obtain ⟨sz,al,rd⟩ := j.load g ok
  refine ⟨⟨by omega,al,rd⟩,?_⟩
  rcases ok with ⟨rfl,h|h|⟨k,h⟩⟩|⟨rfl,x,_,hi,h⟩
  · subst v;right
    simp only [inside,V3.Args.header,TripleSite.args]
    omega
  · subst v;right
    exact inside_offset (j.boundsValid g 0) (d := 8) (by change 8+8 ≤ 16;decide) (by decide)
  · exact False.elim ((by decide : Quic.Put24.Contract.Profile.linuxRV.stack ≠ 8) k)
  · subst v;left
    exact inside_offset g.input (d := x) hi (by decide)

theorem decoderApart (e : Loaded l a) {v : Address}
    (ok : V3.CanWrite (j.args .linuxRV a.b i) v 8) {n : Nat} (hn : n < 8) :
    ¬ decoderFoot a j (a.physical (atByte v n)).toNat := by
  obtain ⟨wr,inside⟩ := decoderWrite e.geometry ok
  rintro (fixed|⟨x,hit,eq⟩)
  · exact e.writesApart v 8 wr n hn fixed
  have same := e.writeInjective v x 8 wr n hn (BitVec.eq_of_toNat_eq eq.symm)
  change atByte v n = x at same
  subst x
  exact (j.inputs (i := i) e.geometry (r := (j.args .linuxRV a.b i).header) (by simp) hit).2
    (offset_in (j.resultValid e.geometry i).1 inside hn)

def decoderInvocation (e : Loaded l a) (d : DecoderLease a) (h : DecoderReady a s j i) :
    V3.RVBody.Call where
  g := decoderGuest e d h
  grants := by
    have g := e.geometry
    refine ⟨h.pc,h.link,h.sp,h.packet,h.bounds,h.output,decoderLoaded e d h,
      fun u q => d.controls u (decoderPreserved e d h q),
      fun u q => e.translation u (decoderPreserved e d h q).1,?_,
      fun u q => d.fetch u (decoderPreserved e d h q),?_,?_,?_,?_,?_⟩
    · intro r mem v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl
      · exact .inl (e.protectedCode v (.inr (.inr hv)))
      · exact .inr ⟨v,hv,rfl⟩
      · exact .inl (d.fixed v hv)
      · exact .inl (e.protectedCode v (.inl (submem (j.sourceInside g i) hv)))
    · intro v ok x n hn
      exact e.writeInjective v x 8 (decoderWrite (a := a) (j := j) (i := i) g ok).1 n hn
    · intro v ok n hn
      exact e.writeLinear v 8 (decoderWrite (a := a) (j := j) (i := i) g ok).1 n hn
    · intro v ok n hn
      exact decoderApart (v := v) (i := i) (j := j) e ok hn
    · intro u q v n ok
      obtain ⟨rd,whereRead⟩ := decoderRead (a := a) (j := j) (i := i) g ok
      exact d.read s u j h.frame.platform (decoderPreserved e d h q) q.2 v n rd whereRead
    · intro u q v ok
      exact d.store u (decoderPreserved e d h q) v
        (decoderWrite (a := a) (j := j) (i := i) g ok).1

end Quic.FrameAck.RISCV64
