import Proofs.QuicSendVNX86Request
import Proofs.QuicSendVNAction
import Proofs.QuicActionX86_64Equal
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}

open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.Action.Registered (address imageX86)

def keyAt (base : Val) (s : Cpu) :=
  actionKey (data s) (actionPC base) (spillAddress s 11) (spillAddress s 9) (spillAddress s 18) (base+74)

def launch (s t : Cpu) : Quic.Action.X86_64.Input :=
  ⟨t,(data s).extent,fun a => canonical a,fun a => canonical a,fun a => canonical a⟩

variable {l : Load os.profile}

theorem targetPC (call : l.actualCall = base+69) : Quic.Action.Registered.continuation l = base+74 := by
  rw [Quic.Action.Registered.continuation,call,address,BitVec.add_assoc]
  cases os <;> rfl

theorem atKey (e : Entry os base s) (h : Prepared base s t)
    (pc : l.actualEntry = actionPC base) (call : l.actualCall = base+69) :
    Quic.Action.X86_64.key (os:=os) l (launch s t) = keyAt base s := by
  have count : t.mem.readSize .q (address t.regs.rdi 16) = s.mem.readSize .q ((data s).actions+16) := by
    rw [h.list]
    exact h.localMem.list e 16 (by have := e.geometry.used;omega)
  have size : (t.mem.readSize .q (address t.regs.rsi 8)).toNat = actionSize (data s).d (data s).s := by
    rw [h.src,address,show spillAddress s 11+BitVec.ofNat 64 8 = spillAddress s 10 by unfold spillAddress;bv_omega,h.amount,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := (actionBounds e.geometry.dBound e.geometry.sBound).2.1;omega)]
  change Quic.Action.Registered.Public.mk l.actualEntry t.regs.rdi (data s).extent t.regs.rsi t.regs.rdx
    t.regs.rsp (Quic.Action.Registered.continuation l) (t.mem.readSize .q (address t.regs.rdi 16)).toNat
    (t.mem.readSize .q (address t.regs.rsi 8)).toNat = _
  rw [count,size,h.list,h.src,h.dst,h.sp,pc,targetPC call];rfl

theorem contract (e : Entry os base s) :
    Quic.Action.Registered.Geometry os.profile imageX86 (keyAt base s) := by
  have z : os.profile.stack = 8 := by cases os <;> rfl
  have lo := e.stackLower
  have hi := e.stackUpper
  have al := e.stackAlign
  have a := slotNat e (n:=11) (by decide)
  have b := slotNat e (n:=9) (by decide)
  have c := slotNat e (n:=18) (by decide)
  refine actionGeometry e.geometry e.actionEnd (fun i hi => (e.actionCode i hi).2.1)
    (by omega) (by omega) (by omega) (by omega) ?_ 54122 (by decide) (by decide +kernel) ?_
  · intro p hp hq
    unfold stackFree outside
    omega
  · unfold offset actionPC
    bv_omega

theorem stackCanonical (e : Entry os base s) (i : Nat) (hi : i ≤ 18) (n : Nat)
    (hn : n ≤ 8*i+8) (p : Val) (inside : (Region.mk (spillAddress s i) n).Contains p) :
    canonical p = true := by
  apply e.stackValid
  have := slotNat e hi
  have := e.stackLower
  unfold Region.Contains at inside
  dsimp only at inside
  unfold stackFree outside
  omega

theorem grant (e : Entry os base s) (h : Prepared base s t)
    (pc : l.actualEntry = actionPC base) (call : l.actualCall = base+69)
    (identity : l.linkedEntry = Quic.Action.Registered.linkedEntry os.profile ∧
      l.linkedCall ∈ Quic.Action.Registered.linkedCalls os.profile) :
    Quic.Action.X86_64.Entry os l (launch s t) := by
  have key := atKey e h pc call
  have used := e.geometry.used
  have off : t.mem.readSize .q (address t.regs.rdi 8) = 24 := by
    rw [h.list]
    exact (h.localMem.list e 8 (by omega)).trans e.geometry.queueOffset
  have len : (t.mem.readSize .q t.regs.rdi).toNat = (data s).extent := by
    rw [h.list]
    have hi := h.localMem.list e 0 (by omega)
    simp [offset] at hi
    rw [hi];rfl
  refine ⟨identity,h.live,h.pc.trans pc.symm,by rw [key];exact contract e,?_,?_,?_,?_,?_,off,len,?_,?_⟩
  · intro i hi
    rw [pc]
    have r := e.actionCode i hi
    exact ⟨(h.localMem.unchanged _ r.2.1.1).trans r.1,r.2.2,r.2.2⟩
  · change t.mem.readSize .q t.regs.rsp = _
    rw [h.sp,h.ret,targetPC call]
  · rw [targetPC call];exact e.codeValid 74 (by decide)
  · change canonical (address t.regs.rsp 8) = true
    rw [h.sp]
    apply e.stackValid
    have b := slotNat e (n:=17) (by decide)
    have := e.stackLower
    rw [show address (spillAddress s 18) 8 = spillAddress s 17 by unfold address spillAddress;bv_omega]
    unfold stackFree outside
    omega
  · change t.regs.rsp.toNat % 16 = 8
    rw [h.sp,slotNat e (by decide)]
    have := e.stackLower
    have := e.stackAlign
    omega
  · rw [key]
    intro r hr a ha
    have ok : canonical a = true := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl
      · exact (e.geometry.queue.allowedAt _ ha).2.2
      · exact stackCanonical e 11 (by decide) 16 (by decide) _ ha
      · have z : os.profile.stack = 8 := by cases os <;> rfl
        exact stackCanonical e 18 (by decide) os.profile.stack (by omega) _ ha
    exact ⟨ok,ok⟩
  · rw [key]
    intro r hr a ha
    have ok : canonical a = true := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl
      · exact (e.geometry.queue.allowedAt _ ha).2.2
      · exact stackCanonical e 9 (by decide) 8 (by decide) _ ha
    exact ⟨ok,ok⟩

end Quic.SendVN.X86_64
