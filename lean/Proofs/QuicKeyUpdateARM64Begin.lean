import Proofs.QuicKeyUpdateARM64Save
import Proofs.QuicKeyUpdateARM64Move
import Proofs.QuicKeyUpdateARM64Seal
import Proofs.QuicKeyUpdateARM64Launch
namespace Quic.KeyUpdate.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base delta a p : Address} {s t u v : State} {os : OS}



open Quic.NextRxKeys.ARM64 (wordRead)
variable {x y : State} {d : Side} {ra : Address}



open Quic.Copy.ARM64 (Executes)

def firstLog (base : Address) (s : State) :=
  (prefixLog base s.sp ++ [⟨base+28,4,[]⟩]) ++ saveLog base (inner s)

def Prepared (base : Address) (s t : State) :=
  ∃ a b c d, Path base s (firstLog base s) a ∧
    Executes (copyPC base) (copyLog base s (reg s 19+1608) 1944 48) a b ∧
    Path base b (moveLog base (inner s)) c ∧
    Executes (copyPC base) (copyLog base s (reg s 19+1896) 1608 48) c d ∧
    Path base d (startLog base (inner s)) t ∧
    Copied (bottom s) 1824 (pointers base s) (reg s 19+1608) 1944 48 s.mem.read8 b.mem.read8 ∧
    Copied (bottom s) 1824 (pointers base s) (reg s 19+1896) 1608 48 b.mem.read8 t.mem.read8

structure Setup (base : Address) (s t : State) (d : Side) : Prop extends ReadyExpand base s t d (base+280) where
  space : reg t 21 = reg s 19+1336
  count : reg t 22 = index d
  location : reg t 23 = KeyUpdate.slot (pointers base s) d

theorem prepare (e : Entry base s) : ∃ t, Prepared base s t ∧ Setup base s t .client := by
  obtain ⟨pre,r,away⟩ := initial e
  have pc : (saved base s).pc = base+32 := by
    change base+28+4 = _
    rw [BitVec.add_assoc];rfl
  obtain ⟨a,p1,f1,ca,sa⟩ := savePath e r pc
  obtain ⟨b,p2,rb⟩ := copyCall e ca (saveTransfer e)
  obtain ⟨c,p3,f3,cc,sc⟩ := movePath e rb.toResident rb.pc (rb.space.trans sa)
  obtain ⟨d,p4,rd⟩ := copyCall e cc (moveTransfer e)
  obtain ⟨t,p5,mem,ready,space,idx,loc⟩ := startPath e rd.toResident rd.pc
  refine ⟨t,⟨a,b,c,d,pre.trans p1,p2,p3,p4,p5,?_,?_⟩,
    ⟨ready,space.trans (rd.space.trans sc),idx,loc⟩⟩
  · exact rb.record.before (away.trans f1) (e.inputs.span (i:=1608) (k:=48) (by decide) (by decide))
  · rw [mem]
    exact rd.record.before f3 (e.inputs.span (i:=1896) (k:=48) (by decide) (by decide))

structure Sealed (base : Address) (s t u : State) (d : Side) : Prop extends Resident base s u where
  pc : u.pc = base+324
  space : reg u 21 = reg s 19+1336
  count : reg u 22 = index d
  copy : Copied (bottom s) 1824 (pointers base s) (inner s) d.slot 32 t.mem.read8 u.mem.read8

theorem commitSecret (e : Entry base s) (r : Setup base s t d) (h : AfterExpand base s t u d (base+280)) :
    ∃ a b, Path base u (sealLog base (inner s)) a ∧
      Executes (copyPC base) (copyLog base s (inner s) d.slot 32) a b ∧ Sealed base s u b d := by
  obtain ⟨resident,pc,_,space,idx,ptr⟩ := h
  obtain ⟨a,p,f,keep,ready,sp,ix⟩ := sealPath e resident pc (ptr.trans r.location)
  obtain ⟨b,run,endCopy⟩ := copyCall e ready (secretTransfer e d)
  exact ⟨a,b,p,run,endCopy.toResident,endCopy.pc,
    endCopy.space.trans (sp.trans (space.trans r.space)),
    endCopy.index.trans (ix.trans (idx.trans r.count)),
    ⟨endCopy.record.data.trans keep,endCopy.record.frame.before f⟩⟩

theorem again (e : Entry base s) (h : Sealed base s t u .client) :
    ∃ v, Path base u (repeatLog base (inner s)) v ∧ Setup base s v .server ∧
      Copied (bottom s) 1824 (pointers base s) (inner s) 1832 32 t.mem.read8 v.mem.read8 := by
  obtain ⟨v,p,mem,ready,space,idx,ptr⟩ := repeatPath e h.toResident h.pc h.count
  refine ⟨v,p,⟨ready,space.trans h.space,idx,ptr⟩,?_⟩
  rw [mem]
  exact h.copy

#print axioms prepare
#print axioms again
end Quic.KeyUpdate.ARM64
