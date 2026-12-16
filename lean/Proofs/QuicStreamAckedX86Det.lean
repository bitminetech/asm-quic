import Expected.QuicStreamAckedX86Execution
import Proofs.QuicStreamAckedLocation
import Proofs.QuicStreamAdvanceX86Unique
import Proofs.QuicStreamAckedX86Complete
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {z : Deployment l a} {u : Cpu}

theorem wrapper_det {p : Address} {e f : Event} (a : Steps p [e] s t) (b : Steps p [f] s u) : t = u := by
  cases a with
  | wrapper site pc live fetch rest =>
    cases rest
    cases b with
    | wrapper site' pc' live' fetch' tail =>
      cases tail
      rename_i i _ j _
      have small (k : Nat) (hk : k ∈ x86Sites) : k < 2^64 :=
        of_decide_eq_true (List.all_eq_true.mp
          (show x86Sites.all (fun q => decide (q < 2^64)) = true by decide +kernel) k hk)
      have eq := pc.symm.trans pc'
      change p + BitVec.ofNat 64 i = p + BitVec.ofNat 64 j at eq
      have eq' : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by bv_omega
      have same := congrArg BitVec.toNat eq'
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (small i site),
        Nat.mod_eq_of_lt (small j site')] at same
      subst j
      rw [fetch] at fetch'
      cases fetch'
      rfl

theorem add_det {k : Site} (x : rawAdd d k s t) (y : rawAdd d k s u) : t = u := by
  obtain ⟨_,run,done⟩ := x
  obtain ⟨_,other,last⟩ := y
  exact (RangesAdd.Registered.complete_unique (step := (insertModel os).step (d.load k) s)
    (done := (insertModel os).complete (d.load k) s)
    RangesAdd.X86_64.transition_deterministic
    (fun _ h _ _ => RangesAdd.X86_64.transition_terminal h) run done other last).2

theorem move_det (h : Ready l a z) {b : Bool} (x : rawMove a b s t) (y : rawMove a b s u) :
    t = u := by
  obtain ⟨_,run,done⟩ := x
  obtain ⟨_,other,last⟩ := y
  have e := h.loaded
  have geo := e.geometry.motion (by cases os <;> exact e.stackAligned)
    (bound_calls e z.children) z.engines b
  exact (StreamAdvance.X86_64.complete_unique geo run other (Option.some.inj done) (Option.some.inj last)).2

theorem raw_det (h : Ready l a z) (s t u : Cpu) (x : stepAt a z.children s t)
    (y : stepAt a z.children s u) : t = u := by
  obtain ⟨k,loc,one⟩ := x
  obtain ⟨j,whereAt,two⟩ := y
  cases (bound_calls h.loaded z.children).location loc whereAt
  cases k with
  | none =>
    obtain ⟨_,run⟩ := one
    obtain ⟨_,other⟩ := two
    exact wrapper_det run other
  | some k =>
    cases k with
    | insert => exact add_det (k := .insert) one two
    | replace => exact add_det (k := .replace) one two
    | drain => exact move_det h (b := true) one two
    | advance => exact move_det h (b := false) one two
    | retry => exact SetLossTimer.RFC9002.First.unique (show rawLoss a s t from one) two

end Quic.StreamAcked.X86_64
