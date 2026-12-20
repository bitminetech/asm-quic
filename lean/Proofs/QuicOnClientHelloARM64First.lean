import Proofs.QuicOnClientHelloNested
import Expected.QuicOnClientHelloARM64Decoder
import Proofs.QuicRd16ARM64Baseline
import Proofs.QuicOnClientHelloARM64Invoke

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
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

open Quic.Rd16 (relativeAddress)
variable {t : Arm64.State}

def wordLog (p : Profile) (b : Buffers) : List Quic.Rd16.TraceEvent :=
  let atSite := relativeAddress (b.child .rd16)
  [(atSite 0, some (slot p b 8,8), none),
   (atSite 4, none, none),
   (atSite 8, none, none),
   (atSite 12, some (slot p b 0,1), none),
   (atSite 16, some (slot p b 0+1,1), none),
   (atSite 20, none, none),
   (atSite 24, none, some (slot p b 16,8)),
   (atSite 28, none, none),
   (atSite 32, none, none)]

theorem decoderFar (e : Loaded l a) (k : Field) :
    44 ≤ (resume k a.b - a.b.child .rd16).toNat := by
  have cancel (x y z : Address) : x+y-(x+z) = y-z := by bv_omega
  rw [resume,← branchTarget e k]
  simp only [BitVec.add_assoc]
  rw [cancel]
  cases k <;> decide +kernel

theorem beforeReturn (e : Loaded l a) (k : Field) :
    Before (resume k a.b) (wordLog os.profile a.b) := by
  have live := before_site (decoderFar e k)
  simp only [wordLog,before_cons,before_nil,and_true]
  repeat' first | constructor | exact live _ (by decide)

theorem noMore {base target : Address} {es : List Quic.Rd16.TraceEvent}
    (run : Quic.Rd16.ARM64.Fetched (Quic.Rd16.ARM64.program base) s es t) (stop : s.pc = target)
    (before : Before target es) : s = t := by
  cases run with
  | done => rfl
  | next _ _ _ =>
    exact False.elim ((before_cons.mp before).1 stop)

theorem firstUnique {base target : Address} {es fs : List Quic.Rd16.TraceEvent} {u : Arm64.State}
    (left : Quic.Rd16.ARM64.Fetched (Quic.Rd16.ARM64.program base) s es t) (right : Quic.Rd16.ARM64.Fetched (Quic.Rd16.ARM64.program base) s fs u)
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

end Quic.OnClientHello.ARM64
