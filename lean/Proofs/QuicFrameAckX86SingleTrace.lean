import Proofs.QuicFrameAckX86SingleEntry
import Proofs.QuicFrameAckX86Launch
import Proofs.QuicFrameAckSingleBinding
import Expected.QuicFrameAckX86Varint
import Proofs.QuicTPReadNested

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPRead (copy_size)
open Quic.TPRead.Registered (Before before_append before_cons before_nil before_flatMap before_site count)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

open Quic.Vget (TraceEvent)

def varintLog (p : Profile) (b : Buffers) (wire : Wire) : List TraceEvent :=
  let base := b.child .single
  let atSite := relativeAddress base
  let pure (off : Nat) : TraceEvent := (atSite off, none, none)
  let ret (off : Nat) : TraceEvent := (atSite off, some (childSP p b, 8), none)
  Quic.Vget.path base (b.slot p) (arg p b 8) (arg p b 16) (count wire) (Quic.TPRead.width wire)
    0 [3, 6] 8 [11, 14, 17, 23, 26, 29] [pure 71, ret 76]
    31 [34, 38] ([43, 46], [48]) 52 [56, 59, 62] 64 [pure 68, ret 70]

theorem varintLog_public (p : Profile) (b : Buffers) (u v : Wire)
    (length : u.length = v.length) (head : Quic.TPRead.width u = Quic.TPRead.width v) :
    varintLog p b u = varintLog p b v := by
  simp only [varintLog,count,copy_size,length,head]

theorem decoderFar (e : Loaded l a) :
    100 ≤ (resume a.b .first - a.b.child .single).toNat := by
  have cancel (x y z : Address) : x+y-(x+z) = y-z := by bv_omega
  have target : a.b.entry + (-58432) = a.b.child .single :=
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

theorem noMore {base target : Address} {es : List TraceEvent}
    (run : Quic.Vget.X86_64.Fetched base s es t) (stop : s.rip = target)
    (before : Before target es) : s = t := by
  cases run with
  | done => rfl
  | next _ _ _ =>
    exact False.elim ((before_cons.mp before).1 stop)

theorem firstUnique {base target : Address} {es fs : List TraceEvent} {u : Cpu}
    (left : Quic.Vget.X86_64.Fetched base s es t) (right : Quic.Vget.X86_64.Fetched base s fs u)
    (before : Before target es) (before' : Before target fs)
    (done : t.rip = target) (done' : u.rip = target) : t = u := by
  induction left generalizing u fs with
  | done => exact noMore right done before'
  | next running step tail ih =>
    cases right with
    | done => exact (noMore (.next running step tail) done' before).symm
    | next _ step' tail' =>
      cases Option.some.inj (step.symm.trans step')
      exact ih tail' (before_cons.mp before).2 (before_cons.mp before').2 done done'

end Quic.FrameAck.X86_64
