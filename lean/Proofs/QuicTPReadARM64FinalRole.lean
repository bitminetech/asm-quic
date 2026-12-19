import Proofs.QuicTPReadARM64FinalChecks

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


structure CommitAt (a : Invocation os) (s : Arm64.State) (off : Nat) : Prop where
  frame : Framed a s
  live : s.status = .Running
  pc : s.pc = a.b.entry + BitVec.ofNat 64 off
  sp : s.sp = a.b.fp os.profile
  conn : reg s 19 = a.b.connection
  ambient : s.vregs = a.initial.vregs ∧ reg s 18 = reg a.initial 18
  bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)

theorem PublishAt.commitAt (e : Loaded l a) (h : PublishAt a s i m q 9) :
    CommitAt a s i := by
  refine ⟨h.frame,h.live,h.pc,h.sp,h.conn,h.ambient,?_⟩
  exact h.mem.prepared.words.saved.keep (by
    intro d v mem
    have size : Quic.TPRead.Registered.frame os.profile = 256 := by cases os <;> rfl
    have eq := List.mem_map_of_mem (f := Prod.fst) mem
    simp [saved] at eq
    rw [size]
    omega)
    e.geometry h.mem.scratch

def finishLog (p : Profile) (b : Buffers) := successLog b ++ restoreLog p b

theorem success (e : Loaded l a) (c : Children Arm64.State) (h : CommitAt a s 1196) :
    ∃ t, Route engine os.profile a.b c ((finishLog os.profile a.b).map Observation.step) s t ∧
      restores a t ∧ reg t 0 = 0 ∧ t.mem = s.mem := by
  obtain ⟨u,path,ready,status,mem⟩ := successStatus e c h.frame h.live h.pc h.sp h.ambient h.bank
  obtain ⟨t,back,abi,zero,kept⟩ := epilogue e ready c status
  refine ⟨t,?_,abi,zero,kept.trans mem⟩
  rw [finishLog,List.map_append];exact path.append back

end Quic.TPRead.ARM64
