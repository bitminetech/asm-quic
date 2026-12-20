import Proofs.QuicTPReadX86TxSelect

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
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
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}


def successLog (b : Buffers) : List Event :=
  [⟨b.entry+1437,2,[]⟩,
   ⟨b.entry+1439,2,[]⟩]

theorem successScope (e : Loaded l a) : Scoped os.profile a.b (successLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1437)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1439)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


def finishLog (p : Profile) (b : Buffers) := successLog b ++ restoreLog p b

theorem success (e : Loaded l a) (c : Children Cpu) (h : CommitAt a s 1437) :
    ∃ t, Route engine os.profile a.b c ((finishLog os.profile a.b).map Observation.step) s t ∧
      restores a t ∧ t.regs.rax = 0 ∧ t.mem = s.mem := by
  let u := outputOp12 s
  have p1 : u.rip = a.b.entry+1439 := by
    change s.rip+2 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (successLog a.b) s (outputOp13 u) := by
    simpa [observe,h.pc,p1,successLog] using (outputOpStep12 e h.frame h.live h.pc).append
      (outputOpStep13 (s := u) e (h.frame.sameMem rfl) h.live p1)
  have target : u.rip + 2 + 5 = a.b.entry + 1446 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+1446) = true :=
    (e.executable _ (e.geometry.site (d := 1446) (by rw [size os];decide))).2
  unfold outputOp13 at path
  rw [target,Cpu.setRipChecked,if_pos canon] at path
  let w := {u with rip := a.b.entry+1446}
  have ready : Ready a w := ⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.ambient,h.bank⟩
  obtain ⟨t,back,abi,zero,kept⟩ := epilogue e ready c (status := 0) rfl
  refine ⟨t,?_,abi,zero,kept⟩
  rw [finishLog,List.map_append];exact (Route.block path (successScope e)).append back

end Quic.TPRead.X86_64
