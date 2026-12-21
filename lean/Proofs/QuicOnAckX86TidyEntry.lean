import Proofs.QuicOnAckX86TidyValues
import Expected.QuicOnAckX86TidyEnv

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.TPWrite.X86_64 (read_word)
open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {slots : List (Nat × Address)} {t : Cpu}

open Quic.StreamAdvance.X86_64 (MemoryFrame)

theorem tidyHit {r : Region} (valid : r.Valid) {i : Nat} (hi : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  have addr := Quic.HeapAlloc.Registered.offset_nat valid (d := i) (w := 1) hi (by decide)
  rw [Region.Contains,addr]
  omega

open Quic.RingTidy.X86_64 (ExecutionEntry OutsideStores)


theorem TidyStart.child (h : TidyStart a r n m slots s) (z : TidyEnv a) :
    Quic.RingTidy.X86_64.memoryImage (a.b.child .tidy) s.mem = RingTidy.X86_64.byteImage := by
  apply z.image
  · intro v hv
    apply h.frame
    rintro (state|scratch)
    · exact (z.fixed v hv).1 state
    · exact (z.fixed v hv).2 scratch

theorem TidyStart.outside (e : Loaded l a) (h : TidyStart a r n m slots s)
    {v : Address} (out : ¬ a.b.state.Contains v) : OutsideStores s v := by
  intro i hi
  rw [h.metadata,BitVec.add_assoc (a.b.connection) 2200 8,BitVec.add_assoc (a.b.connection) 2200 16]
  have no (d : Nat) (fit : d+8 ≤ 2520) :
      v ≠ a.b.connection + BitVec.ofNat 64 d + BitVec.ofNat 64 i := by
    intro eq
    apply out
    rw [eq]
    have ok := e.geometry.connHit (d := d) (n := 8) fit (by decide)
    exact submem ok (tidyHit (subvalid e.geometry.state ok) (i := i) hi)
  exact ⟨no 2208 (by decide),no 2216 (by decide)⟩

theorem TidyStart.executionEntry (e : Loaded l a) (z : TidyEnv a) (h : TidyStart a r n m slots s) :
    ExecutionEntry (a.b.child .tidy) s := by
  have g := e.geometry
  obtain ⟨cap,hd,num⟩ := h.dimensions e
  refine ⟨h.pc,h.live,h.child z,?_,(z.executable _ (tidyHit z.valid (i := 11) (by change 11 < 66;decide))).2,
    (z.executable _ (tidyHit z.valid (i := 55) (by change 55 < 66;decide))).2,?_,?_,?_,?_,?_,?_⟩
  · rw [h.sp,childSP,g.nested_aligned];cases os <;> rfl
  · rw [cap];exact h.shape.limit
  · rw [hd,cap];exact (h.shape.start h.nonempty)
  · rw [num,cap];exact h.shape.bounded
  · intro i hi
    exact h.outside e (fun hit => (z.fixed _ (tidyHit z.valid (i := i) hi)).1 hit)
  · intro i hi
    rw [h.sp]
    apply h.outside e
    intro hit
    have ar : Quic.HeapFree.Registered.inside (a.b.scratch os.profile) (childSP os.profile a.b) 8 := by
      have st : os.profile.stack = 8 := by cases os <;> rfl
      simp only [Quic.HeapFree.Registered.inside,childSP,Buffers.scratch,g.nested_sp,g.stack_nat]
      have := g.below
      have := g.fp_nat
      unfold writable depth at *
      rw [st] at *
      omega
    have st := offset_in g.scratch ar (d := i) hi
    exact (List.pairwise_cons.mp g.apart).1 (a.b.stack os.profile) (by simp) _ hit
      (submem (Geometry.scratchStack _ _) st)
  · rw [h.link]
    exact (e.executable _ (g.site (d := 843) (by rw [size os];decide))).2

end Quic.OnAck.X86_64
