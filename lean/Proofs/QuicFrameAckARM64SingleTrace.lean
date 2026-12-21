import Proofs.QuicFrameAckARM64SingleEntry
import Proofs.QuicFrameAckARM64Launch
import Proofs.QuicFrameAckSingleBinding
import Expected.QuicFrameAckARM64Varint
import Proofs.QuicTPReadNested

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Quic.TPRead (copy_size)
open Quic.TPRead.Registered (Before before_append before_cons before_nil before_flatMap before_site count)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

def varintLog (p : Profile) (b : Buffers) (wire : Wire) : List Quic.Vget.TraceEvent :=
  let base := b.child .single
  let pure (off : Nat) : Quic.Vget.TraceEvent := (relativeAddress base off, none, none)
  Quic.Vget.path base (b.slot p) (arg p b 8) (arg p b 16) (count wire) (Quic.TPRead.width wire)
    0 [4] 8 [12, 16, 20, 24, 28] [pure 80, pure 84]
    32 [36, 40] ([44, 48], []) 52 [56, 60, 64] 68 [pure 72, pure 76]

theorem varintLog_public (p : Profile) (b : Buffers) (u v : Wire)
    (length : u.length = v.length) (head : Quic.TPRead.width u = Quic.TPRead.width v) :
    varintLog p b u = varintLog p b v := by
  simp only [varintLog,count,copy_size,length,head]

theorem decoderFar (e : Loaded l a) :
    100 ≤ (resume a.b .first - a.b.child .single).toNat := by
  have cancel (x y z : Address) : x+y-(x+z) = y-z := by bv_omega
  have target : a.b.entry + (-57520) = a.b.child .single :=
    Call.relocate .first e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
  rw [resume,← target,cancel]
  decide +kernel

theorem beforeReturn (e : Loaded l a) (wire : Wire) :
    Before (resume a.b .first) (varintLog os.profile a.b wire) := by
  have live := before_site (decoderFar e)
  unfold varintLog Quic.Vget.path
  dsimp only
  split
  · simp only [List.map_cons,List.map_nil,before_append,before_cons,before_nil,and_true]
    repeat' first | constructor | exact live _ (by decide)
  · split <;> simp only [List.map_cons,List.map_nil,before_append,before_cons,before_nil,before_flatMap,and_true]
    all_goals repeat' first | constructor | exact live _ (by decide) | intro

theorem noMore {base target : Address} {es : List Quic.Vget.TraceEvent}
    (run : Quic.Vget.ARM64.Fetched (Quic.Vget.ARM64.program base) s es t) (stop : s.pc = target)
    (before : Before target es) : s = t := by
  cases run with
  | done => rfl
  | next _ _ _ =>
    exact False.elim ((before_cons.mp before).1 stop)

theorem firstUnique {base target : Address} {es fs : List Quic.Vget.TraceEvent} {u : Arm64.State}
    (left : Quic.Vget.ARM64.Fetched (Quic.Vget.ARM64.program base) s es t) (right : Quic.Vget.ARM64.Fetched (Quic.Vget.ARM64.program base) s fs u)
    (before : Before target es) (before' : Before target fs)
    (done : t.pc = target) (done' : u.pc = target) : t = u := by
  induction left generalizing u fs with
  | done => exact noMore right done before'
  | next running step tail ih =>
    cases right with
    | done => exact (noMore (.next running step tail) done' before).symm
    | next _ step' tail' =>
      cases Option.some.inj (step.symm.trans step')
      exact ih tail' (before_cons.mp before).2 (before_cons.mp before').2 done done'

end Quic.FrameAck.ARM64
