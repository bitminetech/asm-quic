import Proofs.QuicTPReadARM64Fields

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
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
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}


def successLog (b : Buffers) : List Event := [⟨b.entry+1196,4,[]⟩,⟨b.entry+1200,4,[]⟩]

theorem successStatus (e : Loaded l a) (c : Children Arm64.State)
    (frame : Framed a s) (live : s.status = .Running) (pc : s.pc = a.b.entry + 1196)
    (sp : s.sp = a.b.fp os.profile) (ambient : s.vregs = a.initial.vregs ∧ reg s 18 = reg a.initial 18)
    (bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)) :
    ∃ t, Route engine os.profile a.b c ((successLog a.b).map Observation.step) s t ∧
      Ready a t ∧ reg t 0 = 0 ∧ t.mem = s.mem := by
  let u := commitOp11 s
  have p : u.pc = a.b.entry + 1200 := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  have first := commitOpStep11 e frame live pc
  have last := commitOpStep12 (s := u) e frame live p
  have scope : Scoped os.profile a.b (successLog a.b) :=
    .cons (e.geometry.observed (d := 1196) (by rw [size os];decide) (by decide) noAccess)
      (.cons (e.geometry.observed (d := 1200) (by rw [size os];decide) (by decide) noAccess) .empty)
  have back : u.pc + 8 = a.b.entry + 1208 := by rw [p,BitVec.add_assoc];rfl
  exact ⟨commitOp12 u,.block (first.append last) scope,⟨frame,live,back,sp,ambient,bank⟩,rfl,rfl⟩

end Quic.TPRead.ARM64
