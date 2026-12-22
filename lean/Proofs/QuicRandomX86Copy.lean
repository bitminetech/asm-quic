import Proofs.QuicRandomX86Fast
import Proofs.QuicRandomX86Rep
namespace Quic.Random.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Random.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {off n k i j : Nat} {v : Cpu} {m l : Mem} {p x : Val}

theorem copyArgs (e : Entry win base s) (h : CopyStart base s t u off n)
    (span : Span s off n) (fast : slow s off = false) :
    ∃ entry : Quic.Copy.X86_64.Entry (copyPC base) u, entry.count = min 32 n := by
  have lo := e.stackLower
  have align := e.stackAlign
  have dg := digestNat e
  have copy := h.source.data.stable
  refine ⟨⟨h.pc,h.live,h.df,?_,min 32 n,?_,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro i hi
    exact (copy.freeRead e (e.copySeparate i hi).1).trans (e.copyLoaded i hi)
  · rw [h.arg,h.amount]
  · rw [h.src];exact span.src
  · rw [h.dest];exact span.fit
  · rw [h.dest,h.src];exact span.apart
  · rw [h.dest]
    intro p hp i hi same
    exact span.hit (Nat.le_refl _) hp (same.symm ▸ (e.copySeparate i hi).1.2.2)
  · rw [h.dest,h.sp]
    intro p hp i hi same
    exact span.hit (Nat.le_refl _) hp (same.symm ▸ (inStack e (slotBusy e (i:=26) (by decide) hi)).2)
  · rw [h.dest,h.arg]
    intro p hp i hi same
    exact span.hit (Nat.le_refl _) hp (same.symm ▸ (inStack e (slotBusy e (i:=9) (by decide) hi)).2)
  · rw [h.sp,slotNat e (by decide)];omega
  · rw [h.dest,h.src,h.arg,slotNat e (by decide)]
    exact ⟨fastAlignment fast,by omega,by omega⟩
  · rw [h.sp,h.ret];exact e.codeValid 211 (by decide)

def copyLog (base : Val) (s : Cpu) (off n : Nat) :=
  Quic.Copy.X86_64.expectedTrace (copyPC base) (cursor s off) (digestPtr s)
    (spillAddress s 9) (spillAddress s 26) (min 32 n)

def resumeLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+211,8,[(.read,spillAddress s 9,8)]⟩,⟨base+219,8,[(.read,spillAddress s 8,8)]⟩,⟨base+227,2,[]⟩]

theorem alignedPath (e : Entry win base s) (span : Span s off n)
    (h : CopyStart base s t u off n) (fast : slow s off = false) :
    ∃ v w, Transfer base (some (copyLog base s off n)) u v ∧
      Path base v (resumeLog base s) w ∧ Sent base s t w off n := by
  obtain ⟨entry,k⟩ := copyArgs e h span fast
  obtain ⟨v,run,pc,live,regs,same,copy⟩ := Quic.Copy.X86_64.call _ _ entry
  rw [h.dest,h.src,h.arg,h.sp,k] at run
  rw [h.sp,h.ret] at pc
  rw [h.dest,h.src,k] at copy
  have moved : Moved s off (min 32 n) u.mem v.mem := copy
  have out := moved.emitted e span h.source.data h.source.hash
  have sp : v.regs.rsp = s.regs.rsp-200 := by
    rw [regs]
    change u.regs.rsp+8 = _
    rw [h.sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have df : v.flags.df = false := (congrArg (fun a => a.1.df) same).trans h.df
  have last : v.mem.readSize .q (v.regs.rsp+136) = offset (cursor s off) (min 32 n) := by
    rw [destSlot sp]
    refine Eq.trans ?_ h.last
    apply read_word_unchanged
    intro i hi
    exact moved.away span (Nat.le_refl _) (inStack e (slotBusy e (by decide) hi)).2
  have code := out.stable.code e
  have p := single211 code pc live
  rw [countSlot sp] at p
  let a := op211 v
  have pcA : a.rip = base+219 := by change v.rip+8 = _;rw [pc,BitVec.add_assoc];rfl
  have q := single219 (s:=a) code pcA live
  rw [destSlot (u:=a) sp] at q
  let b := op219 a
  have pcB : b.rip = base+227 := by change a.rip+8 = _;rw [pcA,BitVec.add_assoc];rfl
  have jump : b.rip+2#64+8#64 = base+237 := by rw [pcB,BitVec.add_assoc,BitVec.add_assoc];rfl
  have r := single227 (s:=b) code pcB live (by rw [jump];exact e.codeValid 237 (by decide))
  refine ⟨_,_,⟨run,?_⟩,p.trans (q.trans r),jump,live,df,sp,?_,?_,last,out⟩
  · simp [copyLog,Quic.Copy.X86_64.expectedTrace,Quic.Copy.X86_64.transfers] <;> omega
  · change v.regs.r15 = _
    rw [regs];exact h.node
  · change v.regs.r12 = _
    rw [regs];exact h.count

#print axioms alignedPath
end Quic.Random.X86_64
