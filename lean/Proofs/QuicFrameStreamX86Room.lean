import Proofs.QuicFrameStreamX86Width

namespace Quic.FrameStream.X86_64

open X86
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.Vget.X86_64 (carry)

def roomLog (p : Buffers) : List Event :=
  [⟨p.entry + 96, 3, []⟩,
   ⟨p.entry + 99, 6, []⟩]

theorem room (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (hi : i < a.input.q.stop) (q : Selected a xs k i s) (p28 : At a s 96) :
    ∃ t, Runs a (roomLog (buffers a)) s t ∧ Selected a xs k i t ∧
      At a t (if a.input.q.stop < i + widthAt a i then 242 else 105) := by
  have z := q.reading
  have h := z.fixed
  have c := h.base
  have cap := a.input.cap
  have width : widthAt a i ≤ 8 := (V3.size _ _ _).2
  have count : (BitVec.ofNat 64 (widthAt a i)).toNat = widthAt a i := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have enough : (BitVec.ofNat 64 a.input.q.stop - BitVec.ofNat 64 i).toNat = a.input.q.stop - i := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def];simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  let u29 := op4c39c0 s
  have r28 := site28 e p28
  have p29 : At a u29 99 := by
    refine ⟨?_,p28.live,p28.frame⟩
    change s.rip + 3 = _
    rw [p28.pc,BitVec.add_assoc]
    rfl
  have run := r28.append (site29 e p29)
  have bit : Cc.b.eval u29.flags = decide (a.input.q.stop < i + widthAt a i) := by
    change (Flags.sub .q s.regs.rax s.regs.r8 s.flags).cf = _
    rw [carry,q.available,q.width,count,enough]
    exact decide_eq_decide.mpr (by omega)
  rw [show op4c39c0 s = u29 from rfl] at run
  let t := {u29 with rip := (buffers a).entry + BitVec.ofNat 64 (if a.input.q.stop < i + widthAt a i then 242 else 105)}
  have eq : op0f8289000000 u29 = t := by
    unfold op0f8289000000 t
    rw [bit,p29.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 99 + 6+137 =
        a.b.entry + BitVec.ofNat 64 242 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 242) (by decide),if_true]
    by_cases b : a.input.q.stop < i + widthAt a i <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,h.words,h.state,h.packet,h.output,h.kind,h.stop,h.src,h.ptr,h.mask⟩,z.cursor⟩,q.first,q.width,q.available⟩,rfl,c.live,c.frame⟩
  simpa only [observe,roomLog,List.cons_append,List.nil_append,p28.pc,p29.pc] using run

end Quic.FrameStream.X86_64
