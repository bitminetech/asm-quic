import Proofs.QuicDerTimeX86Size

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {n i : Nat}

structure Issued (a : Invocation os) (s : Cpu) (n i : Nat) : Prop where
  cursor : Cursor a s n i
  frame : Framed a s
  bank : Bank a (bytes s.mem)
  parsed : Parsed os.profile a.b a.input n i (bytes s.mem)
  staged : Staged a s i (piece a.input n i)

def issueLog (b : Buffers) : List Event :=
  [⟨b.entry + 128, 5, []⟩,
   ⟨b.entry + 133, 3, []⟩,
   ⟨b.entry + 136, 3, []⟩,
   ⟨b.entry + 139, 5, [(.write,frameBase b - 8,8)]⟩]

theorem returnArea (g : Geometry os.profile a.b) :
    inside (a.b.scratch os.profile) (frameBase a.b - 8) 8 ∧
    (frameBase a.b - 8).toNat + 8 = (a.b.stage os.profile).toNat := by
  have h := g.below
  have size : os.profile.stack = 8 := by cases os <;> rfl
  have length : Registered.frame os.profile = 120 := by cases os <;> rfl
  rw [frame_eq _ os]
  have left := g.nested
  unfold Buffers.childSP at left
  rw [size] at left
  refine ⟨left,?_⟩
  rw [stageBase,frame_eq _ os,BitVec.toNat_sub_of_le]
  · rw [g.fp_nat,length]
    unfold writable at h
    rw [size,length] at h
    change _ - 8 + 8 = _
    omega
  · rw [BitVec.le_def,g.fp_nat,length]
    unfold writable at h
    rw [size,length] at h
    change 8 ≤ _
    omega

theorem issue (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6)
    (c : Sized a s n i) : ∃ t, Runs a (issueLog a.b) s t ∧ Issued a t n i := by
  have it := c.it
  have g := e.geometry
  have bound := sh.fits hi
  have small : (BitVec.ofNat 64 (piece a.input n i).length).toNat = (piece a.input n i).length := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have p0 := it.atPC
  let u1 := op488d7c2408 s
  have r0 := site34 e p0
  have p1 : At a u1 133 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.rip + 5 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  let u2 := op4889e6 u1
  have r1 := site35 e p1
  have p2 : At a u2 136 := by
    refine ⟨?_,p1.live,p1.frame⟩
    change u1.rip + 3 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  let u3 := op4c89e2 u2
  have r2 := site36 e p2
  have p3 : At a u3 139 := by
    refine ⟨?_,p2.live,p2.frame⟩
    change u2.rip + 3 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  let v := ope830ffffff u3
  have link : a.b.entry = a.b.digitsEntry + 64 := by cases os <;> exact e.link.target.symm
  have jump : u3.rip+5+(-208) = a.b.digitsEntry := by
    rw [p3.pc]
    unfold buffers
    rw [link]
    bv_omega
  have ret : u3.rip+5 = a.b.resume os.profile := by
    rw [p3.pc,BitVec.add_assoc]
    cases os <;> rfl
  have canon : canonical a.b.digitsEntry = true := by
    refine (e.executable _ ⟨a.b.parser os.profile,by simp [Buffers.images],?_⟩).2
    have pos : 0 < DerDigits.imageExtent os.profile := by cases os <;> decide
    simp only [Buffers.parser,Region.Contains];omega
  have r3 := site37 e p3 (by rw [jump]; exact canon)
  have sp : u3.regs.rsp = frameBase a.b := it.stack
  have slot := returnArea (a := a) g
  have mem : v.mem = s.mem.writeSize .q (frameBase a.b - 8) (a.b.resume os.profile) := by
    change u3.mem.writeSize .q (u3.regs.rsp-8) (u3.rip+5) = _
    rw [sp,ret]
    rfl
  obtain ⟨f,eq⟩ := store_at e p0.frame (.inr slot.1) mem
  have delta : ChangedWithin (frameBase a.b - 8).toNat (a.b.stage os.profile).toNat
      (bytes s.mem) (bytes v.mem) := by
    rw [eq]
    exact ChangedWithin.store _ _ (Nat.le_refl _) (Nat.le_of_eq slot.2)
  have change : Work os.profile a.b (bytes s.mem) (bytes v.mem) := by
    intro j diff
    have := delta j diff
    have sz : os.profile.stack = 8 := by cases os <;> rfl
    have endAt := slot.2
    unfold workStart
    rw [sz]
    omega
  have dst : s.regs.rsp = a.b.stage os.profile := by rw [it.stack,stageBase]
  refine ⟨v,?_,?_,f,bank_update e it.bank change.localChange,it.parsed.work g (by omega) change,
    jump,?_,?_,p3.live,congrArg (· + 8) dst,dst,it.cursor.ptr,?_,?_,f.text e⟩
  · have path := r0.append (r1.append (r2.append r3))
    simp only [observe,List.cons_append,List.nil_append,p0.pc,p1.pc,p2.pc,p3.pc,sp] at path
    exact path
  · have h := it.cursor
    exact ⟨h.pos,h.width,h.ptr,h.tag,h.ambient⟩
  · change u3.regs.rsp - 8 = _
    rw [sp,frame_eq _ os]
    cases os <;> rfl
  · change v.mem.readSize .q (u3.regs.rsp - 8) = _
    rw [sp,read_word _ _ (subvalid g.scratch slot.1),eq,wordWritten]
  · rw [read_word _ _ g.countCell.fit,delta.word (.inr (Nat.le_refl _)),c.extent,small]
  · have copied := c.copied.before (q := bytes v.mem) (fun j h => by have := delta j h; omega)
    exact copied.slice g bound _ (byteAt v.mem)

end Quic.DerTime.X86_64
