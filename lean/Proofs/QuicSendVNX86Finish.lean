import Proofs.QuicSendVNX86IDs
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}


def endLog (base sp ptr : Val) : List Event :=
  ⟨base+355,6,[(.write,ptr,4)]⟩ :: popLog base sp

theorem finish (e : Entry os base s) (h : At base s t 355 (changed s))
    (ptr : t.regs.rax = offset (offset (data s).slot (71+(data s).s)) (data s).d)
    (part : Payload s t.mem (7+(data s).s+(data s).d) (withIDs (data s) s.mem.read (nonce s))) :
    ∃ u, Path base t (endLog base s.regs.rsp (offset (offset (data s).slot (71+(data s).s)) (data s).d)) u ∧
      Exit s u := by
  have path := single355 (s:=t) (h.ready.stable.code e) h.pc h.live
  have store := h.ready.emitFour e part (by unfold packetSize;omega) 1 (.inr rfl)
  dsimp only at store
  have addr : offset (data s).slot (64+(7+(data s).s+(data s).d)) = t.regs.rax := by
    rw [ptr,plus,← Nat.add_assoc,← Nat.add_assoc]
  rw [addr] at store
  have back : Back base s (op355 t) := by
    refine ⟨?_,h.live,h.sp,store.1.stable⟩
    change t.rip+6 = _
    rw [h.pc];exact plus _ _ 6
  obtain ⟨u,q,mem,sp,ret,live,nv,_,df⟩ := restorePath e back
  refine ⟨u,?_,sp,ret,live,nv,df.trans h.df,?_⟩
  · rw [← ptr];exact path.trans q
  · rw [mem]
    exact finishPacket e.geometry h.ready.slot store.1.reserved (endian (op355 t).mem) rfl store.2

def firstLog (base sp hdr : Val) (l : Layout) :=
  leadLog base (sp-136) (l.slot+64) hdr ++
    (localLog base l.scid (offset l.slot 70) 231 l.s ++ sizeLog base (offset l.slot (70+l.s)) hdr)

theorem toDestination (e : Entry os base s) (h : Drawn base s t) :
    ∃ u, Path base t (firstLog base s.regs.rsp s.regs.rdi (data s)) u ∧
      At base s u 300 (changed s) ∧ u.regs.rdi = offset (data s).slot (71+(data s).s) ∧
      u.regs.rsi = (data s).dcid ∧ u.regs.rdx = BitVec.ofNat 64 (data s).d ∧
      Payload s u.mem (7+(data s).s) (withSize (data s) s.mem.read (nonce s)) := by
  obtain ⟨v,p,r,dst,src,amt,leadBytes⟩ := startPacket e h
  obtain ⟨w,q,next,ptr,bytes⟩ := local231 e r (k:=6) (r.ready.slot.source e.geometry)
    dst src amt r.ready.slot.sourceUnaligned leadBytes
  obtain ⟨u,z,out⟩ := destSize e next ptr bytes
  exact ⟨u,p.trans (q.trans z),out⟩

abbrev alignedDest (l : Layout) := alignedPair (offset l.slot (71+l.s)) l.dcid

def finalLog (base sp : Val) (l : Layout) :=
  endLog base sp (offset (offset l.slot (71+l.s)) l.d)

def directLog (base sp hdr : Val) (l : Layout) :=
  firstLog base sp hdr l ++
    (localLog base l.dcid (offset l.slot (71+l.s)) 300 l.d ++ finalLog base sp l)

theorem direct (e : Entry os base s) (h : Drawn base s t) (al : ¬ alignedDest (data s)) :
    ∃ u, Path base t (directLog base s.regs.rsp s.regs.rdi (data s)) u ∧ Exit s u := by
  obtain ⟨v,p,r,dst,src,amt,part⟩ := toDestination e h
  have eq : 64+(7+(data s).s) = 71+(data s).s := by omega
  have span := r.ready.slot.destination e.geometry
  unfold alignedDest at al
  rw [← eq] at dst span al
  obtain ⟨w,q,next,ptr,bytes⟩ := local300 e r span dst src amt al part
  rw [eq] at ptr q
  obtain ⟨u,z,out⟩ := finish e next ptr bytes
  exact ⟨u,p.trans (q.trans z),out⟩

def beforeLog (base sp hdr : Val) (l : Layout) :=
  firstLog base sp hdr l ++ (testLog base 300 ++ saveLogAt base (sp-136) 311)

def afterLog (base sp : Val) (l : Layout) :=
  resumeLog base (sp-136) 335 ++ finalLog base sp l

theorem indirect (e : Entry os base s) (h : Drawn base s t) (al : alignedDest (data s)) :
    ∃ a b u, Path base t (beforeLog base s.regs.rsp s.regs.rdi (data s)) a ∧
      Quic.Copy.X86_64.Executes (copyPC base)
        (copyLog base s (data s).dcid (71+(data s).s) (data s).d) a b ∧
      Path base b (afterLog base s.regs.rsp (data s)) u ∧ Exit s u := by
  obtain ⟨v,p,r,dst,src,amt,part⟩ := toDestination e h
  obtain ⟨a,b,w,q,body,f,next,ptr,_,bytes,same⟩ :=
    transfer300 e r dst src amt al (r.ready.slot.destination e.geometry)
  rw [show 71+(data s).s = 64+(7+(data s).s) by omega] at same bytes
  have done := part.append r.ready.slot (by unfold packetSize;omega) same bytes
  obtain ⟨u,z,out⟩ := finish e next ptr done
  exact ⟨a,b,u,p.trans q,body,f.trans z,out⟩

#print axioms indirect
#print axioms direct
end Quic.SendVN.X86_64
