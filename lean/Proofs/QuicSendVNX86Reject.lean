import Proofs.QuicSendVNX86Branch
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}

open Quic.Action.Registered (Completed rollbackBytes)
open Quic.Action (append_eq_none append_eq_some)

def declinedLog (base : Val) (s : Cpu) : List Event :=
  ⟨base+74,3,[]⟩ :: ⟨base+77,6,[]⟩ :: popLog base s.regs.rsp

theorem fitIff (s : Cpu) (base : Val) :
    Fits (inputs s.mem.read (s.mem.readSize .q) (pointers s)) ↔ (keyAt base s).fits := by
  unfold Fits
  rw [size_eq]
  rfl

theorem rejected (e : Entry os base s) (h : Prepared base s t) (r : Returned base s u)
    (done : Completed (keyAt base s) 1 t.mem.read u.mem.read)
    (short : ¬ (keyAt base s).fits) :
    ∃ v, Path base u (declinedLog base s) v ∧ Exit s v := by
  have failed : (keyAt base s).commit 1 = none := append_eq_none (Nat.lt_of_not_ge short)
  have status : u.regs.rax = 1 := by rw [r.status,failed];rfl
  have code := r.stable.code e
  have p := single74 (s:=u) code r.pc r.live
  let w := op74 u
  have pc : w.rip = base+77 := by change u.rip+3 = _;rw [r.pc,BitVec.add_assoc];rfl
  have flag : Cc.ne.eval w.flags = true := by
    change Cc.ne.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = true
    rw [status];rfl
  have jump : w.rip+6#64+278#64 = base+361 := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have q := single77Yes (s:=w) code pc r.live flag (by rw [jump];exact e.codeValid 361 (by decide))
  have back : Back base s (op77Yes w) := ⟨jump,r.live,r.sp,r.stable⟩
  obtain ⟨v,path,mem,sp,ret,live,nv,_,df⟩ := restorePath e back
  refine ⟨v,p.trans (q.trans path),sp,ret,live,nv,df.trans r.df,?_⟩
  have frame (a : Val) (ha : stackFree s a) : v.mem.read a = s.mem.read a := by
    have eq := rollbackBytes (contract e) done short
    change v.mem.read a = _
    rw [mem]
    change u.mem.read a = _
    rw [eq]
    exact h.localMem.unchanged _ ha
  apply no_space (mt (fitIff s base).mp short) _ _ frame
  · apply read_word_unchanged
    intro j hj
    exact frame _ (e.geometry.node.word 256 (by decide) j hj).1
  · apply read_word_unchanged
    intro j hj
    exact frame _ (e.geometry.queue.word 16 (by have := e.geometry.used;omega) j hj).1

#print axioms rejected
end Quic.SendVN.X86_64
