import Proofs.QuicFrameAckRISCV64SingleEntry
import Proofs.QuicFrameAckRISCV64Launch
import Proofs.QuicFrameAckSingleBinding
import Expected.QuicFrameAckRISCV64Varint
import Proofs.QuicTPReadNested

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.TPRead (copy_size)
open Quic.TPRead.Registered (Before before_append before_cons before_nil before_flatMap before_site count)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

open Quic.Vget (TraceEvent)

def varintLog (b : Buffers) (wire : Wire) : List TraceEvent :=
  let base := b.child .single
  let pure (off : Nat) : TraceEvent := (relativeAddress base off, none, none)
  Quic.Vget.path base (b.slot .linuxRV) (arg .linuxRV b 8) (arg .linuxRV b 16) (count wire) (Quic.TPRead.width wire)
    0 [2] 4 [8, 12, 14, 18] [pure 56, pure 58]
    22 [24] ([28], [32]) 36 [40, 42, 46, 48] 50 [pure 52, pure 54]

theorem varintLog_public (b : Buffers) (u v : Wire)
    (length : u.length = v.length) (head : Quic.TPRead.width u = Quic.TPRead.width v) :
    varintLog b u = varintLog b v := by
  simp only [varintLog,count,copy_size,length,head]

theorem decoderFar (e : Loaded l a) :
    100 ≤ (resume a.b .first - a.b.child .single).toNat := by
  have cancel (x y z : Address) : x+y-(x+z) = y-z := by bv_omega
  have target : a.b.entry + (-48432) = a.b.child .single :=
    Call.relocate .first e.incoming.1 e.located e.link (by decide +kernel)
  rw [resume,← target,cancel]
  decide +kernel

theorem beforeReturn (e : Loaded l a) (wire : Wire) :
    Before (resume a.b .first) (varintLog a.b wire) := by
  have live := before_site (decoderFar e)
  unfold varintLog Quic.Vget.path
  dsimp only
  split
  · simp only [List.map_cons,List.map_nil,before_append,before_cons,before_nil,and_true]
    repeat' first | constructor | exact live _ (by decide)
  · split <;> simp only [List.map_cons,List.map_nil,before_append,before_cons,before_nil,before_flatMap,and_true]
    all_goals repeat' first | constructor | exact live _ (by decide) | intro

theorem observedPC {base : Address} {event : TraceEvent}
    (h : Quic.Vget.RISCV64.observeAt base s = some event) :
    s.regs.get? .PC = some event.1 := by
  unfold Quic.Vget.RISCV64.observeAt at h
  cases eq : s.regs.get? .PC with
  | none => simp [eq] at h
  | some pc =>
    simp only [eq,Option.bind_eq_bind,Option.bind_some] at h
    split at h <;> simp [Option.bind_eq_some_iff] at h
    all_goals first
      | (obtain ⟨_,_,rfl⟩ := h; rfl)
      | (subst event; rfl)

theorem noMore {base target : Address} {es : List TraceEvent}
    (run : Quic.Vget.RISCV64.Fetched base s es t) (stop : s.regs.get? .PC = some target)
    (before : Before target es) : s = t := by
  cases run with
  | done => rfl
  | next obs _ _ =>
    exact False.elim ((before_cons.mp before).1 (Option.some.inj ((observedPC obs).symm.trans stop)))

theorem firstUnique {base target : Address} {es fs : List TraceEvent} {u : RAMMachine}
    (left : Quic.Vget.RISCV64.Fetched base s es t) (right : Quic.Vget.RISCV64.Fetched base s fs u)
    (before : Before target es) (before' : Before target fs)
    (done : t.regs.get? .PC = some target) (done' : u.regs.get? .PC = some target) : t = u := by
  induction left generalizing u fs with
  | done => exact noMore right done before'
  | next obs step tail ih =>
    cases right with
    | done => exact (noMore (.next obs step tail) done' before).symm
    | next _ step' tail' =>
      rw [step] at step'
      cases step'
      exact ih tail' (before_cons.mp before).2 (before_cons.mp before').2 done done'

end Quic.FrameAck.RISCV64
