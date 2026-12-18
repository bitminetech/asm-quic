import Proofs.QuicCertExtsX86Fill

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



variable {d : Target} {i start : Nat} {critical : Bool}
variable {x y z : UInt8}

def issuePolicyLog (b : Buffers) (os : OS) : List Event :=
  [⟨b.entry + 801,5,[]⟩,
   ⟨b.entry + 806,5,[]⟩,
   ⟨b.entry + 811,5,[]⟩,
   ⟨b.entry + 816,5,[(.write,frameBase b - 8,8)]⟩]

theorem issuePolicyScope (e : Loaded load a) :
    Scoped os.profile a.b (issuePolicyLog a.b os) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 801) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 806) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 811) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 816) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,frameBase a.b - 8,8) from .inr (returnCell (a := a) g).1))) ?_
  exact Scoped.empty

theorem issuePolicy (e : Loaded load a) (c : ForPolicy a s 801 d i)
    (data : PolicyData os.profile a.b (bytes s.mem) x y z) :
    ∃ t, Runs a (issuePolicyLog a.b os) s t ∧ Framed a t ∧ Bank a (bytes t.mem) ∧ Kept s t ∧
      PolicyStaged a t [x,y,z] ∧ ChangedWithin (workStart os.profile a.b) ((a.b.stage os.profile).toNat)
        (bytes s.mem) (bytes t.mem) := by
  have g := e.geometry
  have h := c.ready.active
  have fit := subvalid g.stack (g.slotInside (off := 72) (n := 8) (by decide) (by decide)).2
  have p := h.atPC
  let u192 := op488d7c2460 s
  have r191 := site191 e p
  have p192 : At a u192 806 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u193 := op488d742468 u192
  have r192 := site192 e p192
  have p193 : At a u193 811 := by
    refine ⟨?_,p192.live,p192.frame⟩
    change u192.rip + 5 = _
    rw [p192.pc,BitVec.add_assoc]
    rfl
  let u194 := op488d542470 u193
  have r193 := site193 e p193
  have p194 : At a u194 816 := by
    refine ⟨?_,p193.live,p193.frame⟩
    change u193.rip + 5 = _
    rw [p193.pc,BitVec.add_assoc]
    rfl
  have run := r191.append (r192.append (r193))
  simp only [observe,p.pc,p192.pc,p193.pc,List.cons_append,List.nil_append] at run
  have slot64 : s.regs.rsp + 96 = a.b.slot os.profile 64 := by
    rw [h.stack];exact slotAt a.b os 64
  have slot72 : s.regs.rsp + 104 = a.b.slot os.profile 72 := by
    rw [h.stack];exact slotAt a.b os 72
  have slot80 : s.regs.rsp + 112 = a.b.slot os.profile 80 := by
    rw [h.stack];exact slotAt a.b os 80

  have jump : u194.rip+5+(-885) = a.b.policyEntry := by
    rw [p194.pc,e.link.policyTarget,BitVec.add_assoc,BitVec.add_assoc];cases os <;> rfl
  have ret : u194.rip+5 = a.b.policyResume os.profile := by
    rw [p194.pc,BitVec.add_assoc];cases os <;> rfl
  have canon : canonical (u194.rip+5+(-885)) = true := by
    rw [jump]
    refine (e.executable _ ⟨a.b.policy os.profile,by simp [Buffers.images],?_⟩).2
    unfold Region.Contains
    cases os <;> simp [Buffers.policy,ExtUnderstood.imageExtent,Quic.DerNext.X86_64.OS.profile]
  let t := ope88bfcffff u194
  have sp : u194.regs.rsp = frameBase a.b := h.stack
  have last := site194 e p194 canon
  simp only [observe,p194.pc,sp] at last
  have path := run.append last
  have kept : Kept s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨slot,atStart,before⟩ := returnCell (a := a) g
  have mem : t.mem = s.mem.writeSize .q (frameBase a.b - 8) (a.b.policyResume os.profile) := by
    change u194.mem.writeSize .q (u194.regs.rsp-8) (u194.rip+5) = _
    rw [sp,ret];rfl
  obtain ⟨f,eq⟩ := store_at e p.frame (.inr slot) mem
  have delta : ChangedWithin (workStart os.profile a.b) ((a.b.stage os.profile).toNat)
      (bytes s.mem) (bytes t.mem) := by
    rw [eq]
    exact ChangedWithin.store _ _ (Nat.le_of_eq atStart.symm) before
  have change : Work os.profile a.b (bytes s.mem) (bytes t.mem) := by
    intro k diff
    have := delta k diff
    omega
  have bank := bank_update e h.bank change.localChange
  have vals := data.returnCell g delta
  refine ⟨t,?_,f,bank,kept,⟨jump,?_,?_,p.live,slot64,slot72,slot80,?_,?_,f.text e⟩,delta⟩
  · exact path
  · change u194.regs.rsp - 8 = _
    rw [sp,frame_eq _ os];cases os <;> rfl
  · change t.mem.readSize .q (u194.regs.rsp - 8) = _
    rw [sp,read_word _ _ (subvalid g.scratch slot),eq,wordWritten]
  · rw [read_word _ _ fit,vals.count];rfl
  · exact vals.slice t.mem.read (fun v => by simp [bytes,Quic.HeapFree.X86_64.bytes,v.isLt])

end Quic.CertExts.X86_64
