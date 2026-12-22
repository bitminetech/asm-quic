import Proofs.QuicSendVNARM64IDs
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}


def endLog (base sp ptr : Address) : List Event :=
  [⟨base+452,4,[(.write,ptr,1)]⟩,⟨base+456,4,[(.write,ptr+1,1)]⟩,⟨base+460,4,[(.write,ptr+2,1)]⟩,
    ⟨base+464,4,[]⟩,⟨base+468,4,[(.write,ptr+3,1)]⟩] ++ restoreLog base sp

theorem finish (e : Entry os base s) (h : At base s t 452 (changed s))
    (ptr : reg t 0 = offset (offset (data s).slot (71+(data s).s)) (data s).d)
    (part : Payload s t.mem (7+(data s).s+(data s).d) (withIDs (data s) s.mem.read8 (nonce s))) :
    ∃ u, Path base t (endLog base (stack s) (offset (offset (data s).slot (71+(data s).s)) (data s).d)) u ∧
      Exit s u := by
  have len := h.ready.slot.length
  unfold Layout.bodyEnd packetSize at len
  let z113 := t
  have pc113 : z113.pc = base+452 := h.pc
  have code := h.ready.stable.code e
  have a0 : reg t 0 = offset (data s).slot (64+(7+(data s).s+(data s).d)) := by
    rw [ptr,plus]
    congr 1 <;> omega
  have w0 : z113.mem.canWrite (reg t 0) 1 = true := by
    rw [a0];exact h.ready.permit e (by omega)
  have p113 := one (s:=z113) (k:=113) code (by decide) pc113 h.live dec113
    (op113_eq _ _ w0)
  let z114 := op113 z113
  have pc114 : z114.pc = base+456 := by
    change z113.pc+4 = _
    rw [pc113,BitVec.add_assoc];rfl
  have store1 : Ready s z114.mem (changed s) ∧
      Payload s z114.mem (7+(data s).s+(data s).d+1)
        (withIDs (data s) s.mem.read8 (nonce s) ++ [0]) := by
    have mem : z114.mem = z113.mem.write8 (reg t 0) 0 := rfl
    rw [mem,a0]
    have q := h.ready.emitByte e part (by unfold packetSize;omega) 0
    dsimp only at q
    exact q
  have a1 : reg t 0+1 = offset (data s).slot (64+(7+(data s).s+(data s).d+1)) := by
    rw [ptr,plus,show offset (data s).slot (71+(data s).s+(data s).d)+1 =
      offset (data s).slot (71+(data s).s+(data s).d+1) from plus _ _ 1]
    congr 1 <;> omega
  have w1 : z114.mem.canWrite (reg t 0+1) 1 = true := by
    rw [a1];exact store1.1.permit e (by omega)
  have p114 := one (s:=z114) (k:=114) (store1.1.stable.code e) (by decide) pc114 h.live dec114
    (op114_eq _ _ w1)
  let z115 := op114 z114
  have pc115 : z115.pc = base+460 := by
    change z114.pc+4 = _
    rw [pc114,BitVec.add_assoc];rfl
  have store2 : Ready s z115.mem (changed s) ∧
      Payload s z115.mem (7+(data s).s+(data s).d+2)
        (withIDs (data s) s.mem.read8 (nonce s) ++ [0,0]) := by
    have mem : z115.mem = z114.mem.write8 (reg t 0+1) 0 := rfl
    rw [mem,a1]
    have q := store1.1.emitByte e store1.2 (by unfold packetSize;omega) 0
    dsimp only at q
    rw [List.append_assoc] at q
    exact q
  have a2 : reg t 0+2 = offset (data s).slot (64+(7+(data s).s+(data s).d+2)) := by
    rw [ptr,plus,show offset (data s).slot (71+(data s).s+(data s).d)+2 =
      offset (data s).slot (71+(data s).s+(data s).d+2) from plus _ _ 2]
    congr 1 <;> omega
  have w2 : z115.mem.canWrite (reg t 0+2) 1 = true := by
    rw [a2];exact store2.1.permit e (by omega)
  have p115 := one (s:=z115) (k:=115) (store2.1.stable.code e) (by decide) pc115 h.live dec115
    (op115_eq _ _ w2)
  let z116 := op115 z115
  have pc116 : z116.pc = base+464 := by
    change z115.pc+4 = _
    rw [pc115,BitVec.add_assoc];rfl
  have store3 : Ready s z116.mem (changed s) ∧
      Payload s z116.mem (7+(data s).s+(data s).d+3)
        (withIDs (data s) s.mem.read8 (nonce s) ++ [0,0,0]) := by
    have mem : z116.mem = z115.mem.write8 (reg t 0+2) 0 := rfl
    rw [mem,a2]
    have q := store2.1.emitByte e store2.2 (by unfold packetSize;omega) 0
    dsimp only at q
    rw [List.append_assoc] at q
    exact q
  have p116 := one (s:=z116) (k:=116) (store3.1.stable.code e) (by decide) pc116 h.live dec116
    (op116_eq _ _)
  let z117 := op116 z116
  have pc117 : z117.pc = base+468 := by
    change z116.pc+4 = _
    rw [pc116,BitVec.add_assoc];rfl
  have a3 : reg t 0+3 = offset (data s).slot (64+(7+(data s).s+(data s).d+3)) := by
    rw [ptr,plus,show offset (data s).slot (71+(data s).s+(data s).d)+3 =
      offset (data s).slot (71+(data s).s+(data s).d+3) from plus _ _ 3]
    congr 1 <;> omega
  have w3 : z117.mem.canWrite (reg t 0+3) 1 = true := by
    rw [a3];exact store3.1.permit e (by omega)
  have p117 := one (s:=z117) (k:=117) (store3.1.stable.code e) (by decide) pc117 h.live dec117
    (op117_eq _ _ w3)
  let z118 := op117 z117
  have pc118 : z118.pc = base+472 := by
    change z117.pc+4 = _
    rw [pc117,BitVec.add_assoc];rfl
  have store4 : Ready s z118.mem (changed s) ∧
      Payload s z118.mem (7+(data s).s+(data s).d+4)
        (withIDs (data s) s.mem.read8 (nonce s) ++ [0,0,0,1]) := by
    have mem : z118.mem = z117.mem.write8 (reg t 0+3) 1 := rfl
    rw [mem,a3]
    have q := store3.1.emitByte e store3.2 (by unfold packetSize;omega) 1
    dsimp only at q
    rw [List.append_assoc] at q
    exact q
  have path := p113.trans (p114.trans (p115.trans (p116.trans (p117))))
  have back : Written base s z118 := ⟨pc118,h.live,h.sp,store4.1.stable⟩
  obtain ⟨u,q,mem,sp,ret,live,_,nv⟩ := restorePath e back
  refine ⟨u,?_,sp,ret,live,nv,?_⟩
  · rw [← ptr];exact path.trans q
  · rw [mem]
    exact finishPacket e.geometry h.ready.slot store4.1.reserved (endian z118.mem) rfl store4.2

def firstLog (base sp hdr : Address) (l : Layout) :=
  leadLog base (l.slot+64) hdr ++
    (localLog base sp l.scid (offset l.slot 70) 66 l.s ++ sizeLog base (offset l.slot (70+l.s)) hdr)

theorem toDestination (e : Entry os base s) (h : Drawn base s t) :
    ∃ u, Path base t (firstLog base (stack s) (reg s 0) (data s)) u ∧
      At base s u 364 (changed s) ∧ reg u 0 = offset (data s).slot (71+(data s).s) ∧
      reg u 1 = (data s).dcid ∧ reg u 2 = BitVec.ofNat 64 (data s).d ∧ reg u 22 = (data s).slot ∧
      Payload s u.mem (7+(data s).s) (withSize (data s) s.mem.read8 (nonce s)) := by
  obtain ⟨v,p,r,dst,src,amt,slot,leadBytes⟩ := startPacket e h
  obtain ⟨w,q,next,ptr,kept,bytes⟩ := inlineIDs e (pc:=66) (.inl rfl) (k:=6)
    (r.ready.slot.source e.geometry) e.scidRead r src dst amt slot leadBytes r.ready.slot.sourceUnaligned
  obtain ⟨u,z,out⟩ := destSize e next ptr kept bytes
  exact ⟨u,p.trans (q.trans z),out⟩

abbrev alignedDest (l : Layout) := alignedPair (offset l.slot (71+l.s)) l.dcid

def finalLog (base sp : Address) (l : Layout) :=
  endLog base sp (offset (offset l.slot (71+l.s)) l.d)

def directLog (base sp hdr : Address) (l : Layout) :=
  firstLog base sp hdr l ++
    (localLog base sp l.dcid (offset l.slot (71+l.s)) 91 l.d ++ finalLog base sp l)

theorem direct (e : Entry os base s) (h : Drawn base s t) (al : ¬ alignedDest (data s)) :
    ∃ u, Path base t (directLog base (stack s) (reg s 0) (data s)) u ∧ Exit s u := by
  obtain ⟨v,p,r,dst,src,amt,slot,part⟩ := toDestination e h
  have eq : 64+(7+(data s).s) = 71+(data s).s := by omega
  have span := r.ready.slot.destination e.geometry
  unfold alignedDest at al
  rw [← eq] at dst span al
  obtain ⟨w,q,next,ptr,_,bytes⟩ := inlineIDs e (pc:=91) (.inr rfl) span e.dcidRead r src dst amt slot part al
  rw [eq] at ptr q
  obtain ⟨u,z,out⟩ := finish e next ptr bytes
  exact ⟨u,p.trans (q.trans z),out⟩

def beforeLog (base sp hdr : Address) (l : Layout) :=
  firstLog base sp hdr l ++ (saveLog base sp 91 ++ testLog base 94 ++ enterLog base 97)

def afterLog (base sp : Address) (l : Layout) :=
  resumeLog base sp 99 ++ finalLog base sp l

theorem indirect (e : Entry os base s) (h : Drawn base s t) (al : alignedDest (data s)) :
    ∃ a b u, Path base t (beforeLog base (stack s) (reg s 0) (data s)) a ∧
      Quic.Copy.ARM64.Executes (copyPC base)
        (copyLog base s (data s).dcid (71+(data s).s) (data s).d) a b ∧
      Path base b (afterLog base (stack s) (data s)) u ∧ Exit s u := by
  obtain ⟨v,p,r,dst,src,amt,slot,part⟩ := toDestination e h
  obtain ⟨a,b,w,q,body,f,next,ptr,_,_,bytes,same⟩ :=
    transfer91 e r dst src amt slot al (r.ready.slot.destination e.geometry) e.dcidRead
  rw [show 71+(data s).s = 64+(7+(data s).s) by omega] at same bytes
  have done := part.append r.ready.slot (by unfold packetSize;omega) same bytes
  obtain ⟨u,z,out⟩ := finish e next ptr done
  exact ⟨a,b,u,p.trans q,body,f.trans z,out⟩

#print axioms indirect
#print axioms direct
end Quic.SendVN.ARM64
