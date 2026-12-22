import Proofs.QuicSendVNX86Draw
import Proofs.QuicSendVNKeyBounds
import Proofs.QuicRandomX86Equal
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}

theorem Drawing.stack (h : Drawing base s t) (e : Entry os base s) (ha : stackFree s a) :
    Quic.Random.X86_64.stackFree t a := by
  unfold Quic.Random.X86_64.stackFree
  rw [h.sp,slotNat e (by decide)]
  have := e.stackLower
  unfold stackFree outside at ha
  unfold outside
  omega

theorem Drawing.counter (h : Drawing base s t) :
    Quic.Random.X86_64.counter t = (pointers s).node+256 := by
  rw [Quic.Random.X86_64.counter,Quic.Random.X86_64.key,h.node,BitVec.add_assoc];rfl

theorem Drawing.free (h : Drawing base s t) (e : Entry os base s)
    (ha : Quic.SendVN.X86_64.free s a) : Quic.Random.X86_64.free t a := by
  refine ⟨h.stack e ha.1,?_,?_⟩
  · rw [Quic.Random.X86_64.counterFree,h.counter];exact ha.2.1
  · rw [Quic.Random.X86_64.dstFree,Quic.Random.X86_64.dst,h.dst,Quic.Random.X86_64.size,h.count]
    exact h.ready.slot.dstFree ha.2.2

theorem randomEntry (e : Entry os base s) (h : Drawing base s t) :
    Quic.Random.X86_64.Entry (win os) (randomPC base) t := by
  have g := e.geometry
  have sp : t.regs.rsp.toNat = s.regs.rsp.toNat-144 := by rw [h.sp,slotNat e (by decide)]
  have lo := e.stackLower
  have hi := e.stackUpper
  have al := e.stackAlign
  have key : Quic.Random.X86_64.key t = (pointers s).node+224 := by
    rw [Quic.Random.X86_64.key,h.node];rfl
  have dst : Quic.Random.X86_64.dst t = (data s).slot+64 := h.dst
  have cnt : Quic.Random.X86_64.size t = 1 := by rw [Quic.Random.X86_64.size,h.count];rfl
  have copy : Quic.Random.X86_64.copyPC (randomPC base) = copyPC base := by
    unfold Quic.Random.X86_64.copyPC randomPC copyPC;bv_omega
  refine ⟨h.pc,h.live,h.df,e.randomEnd,?_,?_,fun i hi => (e.randomSeparate i hi).2,?_,
    by omega,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,e.shaEnd,e.shaCanonical,?_⟩
  · intro i hi
    have len : (Quic.Random.X86_64.text (win os)).length = 263 := by cases os <;> decide +kernel
    exact (h.ready.stable.clearRead e (e.randomSeparate i (by rwa [len] at hi)).1).trans (e.randomCode i hi)
  · exact fun i hi => h.free e (e.randomSeparate i hi).1
  · rw [Quic.Random.X86_64.returnPC,h.sp,h.ret];exact e.codeValid 201 (by decide)
  · exact fun a ha => e.stackValid a (fun free => ha (h.stack e free))
  · rw [h.node];exact g.node.bound
  · rw [key];exact g.keySlice.bound
  · rw [key,g.keyNat];have := g.nodeAlign;omega
  · rw [dst,cnt];exact h.ready.slot.dstEnd
  · rw [key]
    intro a ha
    have hit := g.keySlice.allowedAt a ha
    refine ⟨h.stack e hit.1,?_,hit.2.2⟩
    rw [Quic.Random.X86_64.dstFree,dst,cnt]
    exact h.ready.slot.dstFree hit.2.1
  · rw [dst,cnt]
    intro a ha
    have hit := h.ready.slot.dstSlice.allowedAt a ha
    exact ⟨h.stack e hit.1,hit.2.2⟩
  · rw [copy];exact e.copyEnd
  · rw [copy]
    intro i hi
    exact (h.ready.stable.clearRead e (e.copySeparate i hi).1).trans (e.copyLoaded i hi)
  · rw [copy]
    exact fun i hi => ⟨h.free e (e.copySeparate i hi).1,(e.copySeparate i hi).2⟩
  · intro i hi
    have here := Crypto.ARM64.Imported.caller_region_contains_offset
      (Crypto.X86_64.imageRegion (shaPC os base)) e.shaEnd i hi
    exact (h.ready.stable.clearRead e (e.shaSeparate _ here)).trans (e.shaLoaded i hi)
  · exact fun a ha => h.free e (e.shaSeparate a ha)

#print axioms randomEntry
end Quic.SendVN.X86_64
