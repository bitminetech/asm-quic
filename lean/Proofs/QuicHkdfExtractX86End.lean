import Expected.QuicHkdfExtractX86Outcome
import Proofs.QuicHkdfExtractX86Start

namespace Quic.HkdfExtract.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

theorem Entry.reserved (e : Entry os base s) (p : Val)
    (allowed : (grants (hmacPC (win os) base) (bottom s) s.regs.rdx).write p) :
    within (bottom s) 1176 p ∨ within s.regs.rdx 32 p := by
  rcases allowed with work | scratch | output
  · left;unfold within at *;omega
  · exact .inl (e.area.stack.sub (i:=992) (j:=160) (by decide) (by decide) p scratch)
  · exact .inr output

theorem Entry.untouched (e : Entry os base s)
    (whereSafe : free s a ∨ s.regs.rsp.toNat-48 ≤ a.toNat ∧ a.toNat < s.regs.rsp.toNat+8) :
    ¬ (grants (hmacPC (win os) base) (bottom s) s.regs.rdx).write a := by
  intro allowed
  rcases e.reserved a allowed with work | output
  · rcases whereSafe with free | spill
    · have off := e.off.mp free.1
      unfold within at work off;omega
    · rw [within,e.low] at work
      have := e.stackLower
      omega
  · rcases whereSafe with free | spill
    · exact free.2 output
    · apply e.area.separate a _ output
      rw [within,e.low]
      have := e.stackLower
      omega

theorem ended (e : Entry os base s) (h : Started os base s t)
    (eff : Effect (hmacPC (win os) base) (bottom s) s.regs.rdx t u
      (input s.mem.read s.regs.rdi) (input s.mem.read s.regs.rsi)) :
    ∃ out, Path base u (popLog base s.regs.rsp) out ∧ Exit s out := by
  have stable : Stable s u.mem := fun p clear =>
    (eff.frame p (e.untouched clear)).trans (h.fixed.stable e p clear)
  have sp : u.regs.rsp = s.regs.rsp-376 := by
    change u.regs.get .rsp = _
    rw [eff.sp,bottom,atByte,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have back : Back base s u := ⟨eff.pc.trans h.ret,eff.live,sp,stable⟩
  obtain ⟨v,run,mem,stack,pc,live,regs,status,df⟩ := restorePath e back
  have direction : u.flags.df = t.flags.df := congrArg (fun p => p.2.2.2.2.2) eff.platform
  refine ⟨v,run,stack,pc,live,regs,df.trans (direction.trans h.prepared.forward),
    status.trans eff.status,?_⟩
  rw [mem]
  refine ⟨eff.result,?_⟩
  intro p off dst
  have safe : free s p ∨ s.regs.rsp.toNat-48 ≤ p.toNat ∧ p.toNat < s.regs.rsp.toNat+8 := by
    by_cases inside : within (bottom s) 1232 p
    · right
      rw [within,e.low] at off inside
      have := e.stackLower
      omega
    · exact .inl ⟨e.off.mpr inside,dst⟩
  refine (stable _ safe).trans (prologueAway e 6 (by decide) ?_)
  rw [within,e.low] at off
  unfold outside
  omega

theorem sameStart (base : Val) (pub : Public s t) : startLog base s = startLog base t := by
  obtain ⟨sp,ptr,_⟩ := pub
  simp only [pointers,Inputs.mk.injEq] at ptr
  simp only [startLog,initLog,clearLog77,clearLog108,zeroLog,selectLog139,selectLog227,
    wordsLog168,wordsLog256,bytesLog219,bytesLog307,launchLog,copyLog,spot,bottom,sp,ptr.1,ptr.2.1]

theorem startBound (base : Val) (s : Cpu) : steps (startLog base s) ≤ 224 := by
  simp only [startLog,selectLog139,selectLog227]
  repeat' split
  all_goals simp [steps,Segment.steps,initLog,saveLog,clearLog77,clearLog108,zeroLog,
    Quic.Zero.X86_64.expectedTrace,Quic.Zero.X86_64.transfers,testLog139,testLog227,
    checkLog144,checkLog232,wordsLog168,wordsLog256,bytesLog219,bytesLog307,launchLog,
    copyLog,Quic.Copy.X86_64.expectedTrace,Quic.Copy.X86_64.transfers,repLog]

end Quic.HkdfExtract.X86_64
