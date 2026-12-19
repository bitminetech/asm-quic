import Proofs.QuicCryptoOutX86WriteByte
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 900000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure Loop (a : Invocation os) (s : Cpu) (pc i : Nat) : Prop where
  base : Base a s pc
  good : a.x.Proceed
  data : Mirror a.b.extent (view (bytes s.mem) a.b.state) (copied a.x i)
  slot : s.regs.r12 = a.b.state + BitVec.ofNat 64 a.x.request.slot
  msg : s.regs.r13 = a.b.msg
  count : s.regs.rdx = BitVec.ofNat 64 a.x.request.count
  dest : s.regs.rdi = buffer a.b a.x
  total : s.regs.rcx = BitVec.ofNat 64 (a.x.queued + a.x.request.count)
  index : s.regs.rax = BitVec.ofNat 64 i

def startCopyLog (p : Buffers) (slot : Nat) : List Event :=
  [⟨p.entry + 179, 4, [(.read, p.state + BitVec.ofNat 64 slot,8)]⟩,
   ⟨p.entry + 183, 3, []⟩,
   ⟨p.entry + 186, 5, [(.read, p.state + BitVec.ofNat 64 slot+8,8)]⟩,
   ⟨p.entry + 191, 3, []⟩,
   ⟨p.entry + 194, 4, [(.read, frameBase p,8)]⟩,
   ⟨p.entry + 198, 3, []⟩,
   ⟨p.entry + 201, 2, []⟩]

theorem startCopyScope (e : Loaded load a) :
    Scoped os.profile a.b (startCopyLog a.b a.x.request.slot) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 256 := size os a.b
  obtain ⟨f,q,_⟩ := e.input.slots g
  have cell : Cell os.profile a.b (frameBase a.b) :=
    e.geometry.cell (d := 0) (by rw [frame_eq _ os];exact (BitVec.add_zero _).symm)
      (by cases os <;> decide) (by decide)
  refine Scoped.cons (g.observed (d := 179) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.state + BitVec.ofNat 64 a.x.request.slot,8) from (.inr (.inr (.inl f.hit)))))) ?_
  refine Scoped.cons (g.observed (d := 183) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 186) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.state + BitVec.ofNat 64 a.x.request.slot+8,8) from (.inr (.inr (.inl q.hit)))))) ?_
  refine Scoped.cons (g.observed (d := 191) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 194) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, frameBase a.b,8) from (.inr (.inr (.inr cell.read)))))) ?_
  refine Scoped.cons (g.observed (d := 198) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 201) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem startCopy (e : Loaded load a) (d : Recorded a s) :
    ∃ z, Runs a (startCopyLog a.b a.x.request.slot) s z ∧ Loop a z 203 0 := by
  have h := d.held
  have c := d.base
  have p := c.here
  obtain ⟨f,q⟩ := e.input.recordedWords e.geometry d.good d.data
  have ready : Mirror a.b.extent (view (bytes s.mem) a.b.state) (copied a.x 0) := by
    rw [copiedZero];exact d.data
  have payload : s.mem.readSize .q (a.b.state + BitVec.ofNat 64 a.x.request.slot) = BitVec.ofNat 64 a.x.destination :=
    (read_word _ _ f.fit).trans f.value
  have queued : s.mem.readSize .q (a.b.state + BitVec.ofNat 64 a.x.request.slot+8) = BitVec.ofNat 64 a.x.queued :=
    (read_word _ _ q.fit).trans q.value
  have cell : Cell os.profile a.b (frameBase a.b) :=
    e.geometry.cell (d := 0) (by rw [frame_eq _ os];exact (BitVec.add_zero _).symm)
      (by cases os <;> decide) (by decide)
  have count : s.mem.readSize .q (frameBase a.b) = BitVec.ofNat 64 a.x.request.count :=
    (read_word _ _ cell.fit).trans h.bank.savedCount
  let u43 := op498b3c24 s
  have r42 := site42 e p
  have p43 : At a u43 183 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u44 := op4801df u43
  have r43 := site43 e p43
  have p44 : At a u44 186 := by
    refine ⟨?_,p43.live,p43.frame⟩
    change u43.rip + 3 = _
    rw [p43.pc,BitVec.add_assoc]
    rfl
  let u45 := op498b4c2408 u44
  have r44 := site44 e p44
  have p45 : At a u45 191 := by
    refine ⟨?_,p44.live,p44.frame⟩
    change u44.rip + 5 = _
    rw [p44.pc,BitVec.add_assoc]
    rfl
  let u46 := op4801cf u45
  have r45 := site45 e p45
  have p46 : At a u46 194 := by
    refine ⟨?_,p45.live,p45.frame⟩
    change u45.rip + 3 = _
    rw [p45.pc,BitVec.add_assoc]
    rfl
  let u47 := op488b1424 u46
  have r46 := site46 e p46
  have p47 : At a u47 198 := by
    refine ⟨?_,p46.live,p46.frame⟩
    change u46.rip + 4 = _
    rw [p46.pc,BitVec.add_assoc]
    rfl
  let u48 := op4801d1 u47
  have r47 := site47 e p47
  have p48 : At a u48 201 := by
    refine ⟨?_,p47.live,p47.frame⟩
    change u47.rip + 3 = _
    rw [p47.pc,BitVec.add_assoc]
    rfl
  let u49 := op31c0 u48
  have r48 := site48 e p48
  have p49 : At a u49 203 := by
    refine ⟨?_,p48.live,p48.frame⟩
    change u48.rip + 2 = _
    rw [p48.pc,BitVec.add_assoc]
    rfl
  have run := r42.append (r43.append (r44.append (r45.append (r46.append (r47.append (r48))))))
  have second : u44.regs.r12 = a.b.state + BitVec.ofNat 64 a.x.request.slot := h.slot
  have stack : u46.regs.rsp = frameBase a.b := c.sp
  have zero (x : Address) : x+0=x := BitVec.add_zero _
  simp only [observe,p.pc,p43.pc,p44.pc,p45.pc,p46.pc,p47.pc,p48.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,h.slot,second,stack,zero,
    List.cons_append,List.nil_append] at run
  refine ⟨u49,run,⟨p49,c.sp,c.bank,c.ambient,c.r14,c.r15⟩,d.good,ready,h.slot,h.msg,?_,?_,?_,rfl⟩
  · change s.mem.readSize .q (s.regs.rsp+0) = _
    rw [zero,c.sp,count]
  · change s.mem.readSize .q (s.regs.r12+0) + s.regs.rbx + s.mem.readSize .q (s.regs.r12+8) = _
    rw [zero,h.slot,h.state,payload,queued,BitVec.add_comm (BitVec.ofNat 64 a.x.destination)];rfl
  · change s.mem.readSize .q (s.regs.r12+8) + s.mem.readSize .q (s.regs.rsp+0) = _
    rw [zero,c.sp,h.slot,queued,count,BitVec.ofNat_add]

end Quic.CryptoOut.X86_64
