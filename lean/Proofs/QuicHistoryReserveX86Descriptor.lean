import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Pointers

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

variable {j : Nat} {data : Bytes} {x : Val}

private theorem spillShort (r : GPR) (i : Nat) (h : At c data j s)
    (idx : Nat) (hi : idx < encodings.length) (pc : off ⟨idx,hi⟩ = j)
    (dec : inst ⟨idx,hi⟩ = ⟨.mov .q (.mem {base := some .rsp,disp := BitVec.ofNat 64 i}) (.reg r),4⟩)
    (f : ScratchSlot os.profile (8+i)) (val : s.regs.get r = x) :
    let t := {spill c s (8+i) x with rip := Offset c.d.b.entry (j+4)}
    Route c s [cpu c.d.key j 4 none (some (Offset (frame c.d.b).base (8+i),8))] t ∧ At c data (j+4) t := by
  subst j
  have inc : s.rip + 4#64 = Offset c.d.b.entry (off ⟨idx,hi⟩+4) := by rw [h.2];exact offPlus _ _ 4
  have mask (z : Val) : z &&& 18446744073709551615#64 = z := BitVec.and_allOnes
  have eq : slot c.d.b os.profile (8+i) = Offset (frame c.d.b).base (8+i) := by
    unfold slot;rw [stackFrame];rfl
  have adj : Offset (frame c.d.b).base (8+i) = Offset (fp c.d.b) i := by
    simp only [Offset,frame,fp,BitVec.ofNat_add];bv_omega
  have safe := spillSafe c f
  rw [eq] at safe
  have ready := h.1.spilled f x
  refine ⟨tick hi h.2 h.1.live h.1.code.caller dec ?_ ?_ ?_,
    ⟨ready.view,ready.code,ready.frame,ready.live,ready.sp,ready.ambient⟩,rfl⟩
  · rw [adj]
    simp [observe,Ea.addr,Ea.offset,Regs.get,h.1.sp,h.2,Offset]
    try rfl
  · exact ⟨(fun _ z => by cases z),(fun _ z => by cases z;exact Or.inr safe)⟩
  · have step := storeWord s r .rsp (BitVec.ofNat 64 i) 4 h.1.live
    rw [show s.regs.get .rsp = _ from h.1.sp,val,inc] at step
    unfold spill
    rw [eq,adj]
    exact step


def descriptorEvents (k : Public) :=
  [cpu k 73 4 (some ((Offset k.b.state k.g.trailer),8)) none,
       cpu k 77 5 (some ((Offset (Offset k.b.state k.g.trailer) 8),8)) none,
       cpu k 82 4 none (some ((Offset (frame k.b).base 8),8)),
       cpu k 86 5 (some ((Offset (Offset k.b.state k.g.trailer) 16),8)) none,
       cpu k 91 5 none (some ((Offset (frame k.b).base 16),8))]

attribute [local irreducible] word readLE

private theorem readFields {i : Nat} {data : Bytes} (h : At c data 73 s)
    (regs : Pointers c s) (ptr : s.regs.r12 = Offset c.d.b.state i) (span : Span c.d i 24) :
    ∃ t, At c data 82 t ∧ Pointers c t ∧ t.regs.r13 = word data i ∧ t.regs.rax = word data (i+8) ∧
      Route c s [cpu c.d.key 73 4 (some (Offset c.d.b.state i,8)) none,
        cpu c.d.key 77 5 (some (Offset (Offset c.d.b.state i) 8,8)) none] t := by
  obtain ⟨p₁,h₁⟩ := loadAt .r12 .r13 0 4 h 20 (by decide) rfl rfl
    (by change s.regs.r12 + 0 = _;rw [ptr];simp) (span.take (by decide)) rfl
  obtain ⟨p₂,h₂⟩ := loadAt .r12 .rax 8 5 h₁ 21 (by decide) rfl rfl
    (by change s.regs.r12 + 8 = _;rw [ptr];exact offPlus _ _ 8)
    (span.part 8 (by decide) (by decide)) rfl
  rw [← offPlus c.d.b.state i 8] at p₂
  exact ⟨_,h₂,regs,rfl,rfl,p₁.cons p₂⟩

private theorem readSize {i : Nat} {data : Bytes} (h : At c data 86 s)
    (ptr : s.regs.r12 = Offset c.d.b.state i) (span : Span c.d i 24) :
    ∃ t, At c data 91 t ∧ t.regs.r13 = s.regs.r13 ∧ t.regs.r15 = s.regs.r15 ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.rbp = s.regs.rbp ∧
      t.regs.r8 = s.regs.r8 ∧ t.mem = s.mem ∧ t.regs.rax = word data (i+16) ∧
      Route c s [cpu c.d.key 86 5 (some (Offset (Offset c.d.b.state i) 16,8)) none] t := by
  obtain ⟨p,hp⟩ := loadAt .r12 .rax 16 5 h 23 (by decide) rfl rfl
    (by change s.regs.r12 + 16 = _;rw [ptr];exact offPlus _ _ 16)
    (span.part 16 (by decide) (by decide)) rfl
  rw [← offPlus c.d.b.state i 16] at p
  exact ⟨_,hp,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,p⟩

theorem readDescriptor (h : At c c.d.a.readByte 73 s) (regs : Pointers c s) :
    ∃ t, At c c.d.a.readByte 96 t ∧ Registers c t .pressure ∧ t.regs.rax = BitVec.ofNat 64 c.d.key.g.times.length ∧
      Route c s (descriptorEvents c.d.key) t := by
  have span := trailerSpan c.d
  obtain ⟨b,h₂,r,old,capacity,first⟩ := readFields h regs regs.2.2.2.2 span
  obtain ⟨state,slots,conn,sent,ptr⟩ := r
  have f := localSlot os (i := 0) (by decide) (by decide)
  have g := localSlot os (i := 8) (by decide) (by decide)
  let cap := BitVec.ofNat 64 c.d.key.g.capacity
  let len := BitVec.ofNat 64 c.d.key.g.times.length
  obtain ⟨p₃,h₃⟩ := spillShort .rax 0 h₂ 22 (by decide) rfl rfl f (x := cap) (capacity.trans (trailerCapacity c.d))
  obtain ⟨a,h₄,ao,ast,aslots,ap,ac,ase,am,al,p₄⟩ := readSize h₃ ptr span
  obtain ⟨p₅,h₅⟩ := spillAt .rax 8 h₄ 24 (by decide) rfl rfl g (x := len) (al.trans (trailerLength c.d))
  have v : localWord c a 0 = cap := by
    unfold localWord;rw [am];exact localWritten c b 0 cap f
  have cap0 := (localOther c a len g (i := 0) (by decide) (by unfold Separate;decide)).trans v
  exact ⟨_,h₅,⟨ast.trans state,aslots.trans slots,ap.trans ptr,ao.trans (old.trans (trailerOld c.d)),
      cap0,localWritten c a 8 len g,ac.trans conn,ase.trans sent⟩,
    al.trans (trailerLength c.d),Route.append first (p₃.cons (p₄.cons p₅))⟩

end Quic.HistoryReserve.X86_64
