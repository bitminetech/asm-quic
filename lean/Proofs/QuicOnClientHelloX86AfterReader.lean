import Proofs.QuicOnClientHelloX86Publish

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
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

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

def statusLog (b : Buffers) : List Event :=
  [⟨b.entry+2434,3,[]⟩,
   ⟨b.entry+2437,2,[]⟩]

theorem statusScope (e : Loaded l a) : Scoped os.profile a.b (statusLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2434)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2437)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def resumeLog (p : Profile) (b : Buffers) (code : Address) : List Event :=
  statusLog b ++ if code = 0 then selectionLog p b else []

theorem resumeBound (p : Profile) (b : Buffers) (code : Address) :
    (resumeLog p b code).length ≤ 7 := by
  unfold resumeLog
  split <;> exact Nat.le_of_ble_eq_true rfl

theorem afterReader {choice : Selection} {code : Address} (e : Loaded l a)
    (c : Children Cpu) (f : ExitAt a s 2434) (h : Carried a s choice)
    (status : s.regs.rax = code) :
    ∃ t, Route engine os.profile a.b c ((resumeLog os.profile a.b code).map Observation.step) s t ∧
      Ready a t ∧ t.regs.rax = code ∧
      bytes t.mem = (if code = 0 then selectedBytes a.b (bytes s.mem) choice else bytes s.mem) := by
  rw [resumeLog]
  have p0 : s.rip = a.b.entry + 2434 := f.pc
  let u := inst2434 s
  have r0 := at_inst2434 e f.frame f.live p0
  have p1 : u.rip = a.b.entry + 2437 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2437 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (statusLog a.b) s (inst2437 u) := by
    simpa [statusLog,observe,p0,p1] using r0.append r1
  have run := Route.block (c := c) path (statusScope e)
  have flag : Cc.ne.eval u.flags = decide (code ≠ 0) := by
    change Cc.ne.eval (Flags.logic .q s.regs.rax s.undefBit.1 s.flags) = _
    have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    rw [status]
    apply Bool.eq_iff_iff.mpr
    simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  simp only [inst2437,flag,decide_eq_true_eq] at run
  by_cases yes : code = 0
  · simp only [yes,ne_eq,not_true_eq_false,if_true,if_false,List.map_append] at run ⊢
    have target : u.rip+2 = a.b.entry+2439 := by rw [p1,BitVec.add_assoc];rfl
    rw [target] at run
    let v := {u with rip := a.b.entry+2439}
    have next : ExitAt a v 2439 := ⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩
    obtain ⟨t,stores,done,result,bytesEq⟩ := publishSelection e c next
      (choice := choice) ⟨h.tls,h.key,h.group,h.length⟩ (status.trans yes)
    exact ⟨t,run.append stores,done,result,bytesEq⟩
  · simp only [if_neg yes,if_pos yes,List.append_nil] at run ⊢
    have target : u.rip+2+72 = a.b.entry+2511 := by rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2511) = true :=
      (e.executable _ (e.geometry.site (d := 2511) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,status,rfl⟩

end Quic.OnClientHello.X86_64
