import Proofs.QuicSendVNX86Random
import Proofs.QuicSendVNAdvance
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}

def changed (s : Cpu) := advanced s.mem.read (s.mem.readSize .q) (pointers s)

structure Drawn (base : Val) (s t : Cpu) : Prop where
  atSite : At base s t 201 (changed s)
  packet : t.mem.readSize .q (spillAddress s 16) = (data s).slot+64
  prefixData : Prefix (data s) (pointers s) s.mem.read t.mem.read
  firstByte : UInt8.ofBitVec (t.mem.read ((data s).slot+64)) =
    nonceByte s.mem.read (s.mem.readSize .q) (pointers s)

theorem drawingBack (e : Entry os base s) (h : Drawing base s t) {pre body post}
    (run : Quic.Random.X86_64.CallRun (win os) (randomPC base) t pre body post u) :
    Drawn base s u := by
  obtain ⟨_,_,_,_,_,_,_,_,pc,sp,live,nv,df,effect,frame⟩ := run
  have top : t.regs.rsp.toNat = s.regs.rsp.toNat-144 := by rw [h.sp,slotNat e (by decide)]
  have lo := e.stackLower
  have key : Quic.Random.X86_64.key t = (pointers s).node+224 := by
    rw [Quic.Random.X86_64.key,h.node];rfl
  have dst : Quic.Random.X86_64.dst t = (data s).slot+64 := h.dst
  have cnt : Quic.Random.X86_64.size t = 1 := by rw [Quic.Random.X86_64.size,h.count];rfl
  rw [key,dst,cnt] at effect
  unfold Quic.Random.X86_64.counterFree Quic.Random.X86_64.dstFree at frame
  rw [h.counter,dst,cnt,top] at frame
  have same : Changed (away (pointers s) (stackFree s)) (offset (data s).slot 64) 1 t.mem.read u.mem.read := by
    intro a free sep
    apply frame a _ free.2 sep
    have ha := free.1
    unfold stackFree outside at ha
    unfold outside;omega
  have kept (a : Val) (low : s.regs.rsp.toNat-136 ≤ a.toNat)
      (high : a.toNat < s.regs.rsp.toNat+8) : u.mem.read a = t.mem.read a := by
    have inside : ¬stackFree s a := by unfold stackFree outside;omega
    refine frame a (by unfold outside;omega) ?_ ?_
    · have bound := e.geometry.node.bound
      change Outside a ((pointers s).node+256) 8
      rw [Outside,e.geometry.ctrNat]
      apply Classical.byContradiction
      intro contra
      exact inside (e.geometry.node.allowedAt _ (by omega)).1
    · apply Classical.byContradiction
      intro contra
      exact inside (h.ready.slot.dstSlice.allowedAt a (by unfold outside at contra;omega)).1
  have prior := initialDraw e.geometry h.ready.slot h.ready.reserved (endian s.mem) (endian t.mem)
    (fun a ha => h.ready.stable.clearRead e ha)
  obtain ⟨res,head,first⟩ := afterDraw e.geometry h.ready.slot h.ready.reserved h.prefixData
    (endian _) prior effect same
  have stable : Stable s u.mem := by
    intro a ha
    refine Eq.trans ?_ (h.ready.stable a ha)
    rcases ha with free | saved
    · exact same a ⟨free.1,free.2.1⟩ (h.ready.slot.dstFree free.2.2)
    · exact kept _ (by omega) saved.2
  rw [Quic.Random.X86_64.returnPC,h.sp,h.ret] at pc
  rw [h.sp] at sp
  unfold nonvolatile at nv
  simp only [Prod.mk.injEq] at nv
  obtain ⟨_,bp,event,size,scratch,node⟩ := nv
  refine ⟨⟨pc,live,df,?_,bp.trans h.header,event.trans h.event,size.trans h.size,
    scratch.trans h.scratch,node.trans h.node,⟨stable,h.ready.slot,res⟩⟩,?_,head,first⟩
  · rw [sp];unfold spillAddress;bv_omega
  · refine Eq.trans ?_ h.packet
    apply read_word_unchanged
    intro i hi
    have := slotByte e (n:=16) (by decide) hi
    exact kept _ (by omega) (by omega)

theorem pairedDraw {s' t' : Cpu} (e : Entry os base s) (e' : Entry os base s')
    (h : Drawing base s t) (h' : Drawing base s' t') (pub : Public s s') :
    ∃ pre body post u v,
      Quic.Random.X86_64.CallRun (win os) (randomPC base) t pre body post u ∧
      Quic.Random.X86_64.CallRun (win os) (randomPC base) t' pre body post v ∧
      Drawn base s u ∧ Drawn base s' v := by
  have p : Quic.Random.X86_64.Public t t' := by
    obtain ⟨sp,ptr,d,_⟩ := pub
    have node : s.regs.r15 = s'.regs.r15 := congrArg Pointers.node ptr
    unfold Quic.Random.X86_64.Public Quic.Random.X86_64.dst Quic.Random.X86_64.size Quic.Random.X86_64.returnPC
    rw [h.node,h'.node,h.dst,h'.dst,h.count,h'.count,h.sp,h'.sp,h.ret,h'.ret,d,node]
    simp [spillAddress,sp]
  obtain ⟨pre,body,post,u,v,a,b⟩ := Quic.Random.X86_64.pairedCall _ _ t t'
    (randomEntry e h) (randomEntry e' h') p
  exact ⟨pre,body,post,u,v,a,b,drawingBack e h a,drawingBack e' h' b⟩

#print axioms pairedDraw
end Quic.SendVN.X86_64
