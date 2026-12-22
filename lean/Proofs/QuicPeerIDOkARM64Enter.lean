import Proofs.QuicPeerIDOkARM64Mark
namespace Quic.PeerIDOk.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}


open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)
open Quic.MessageHash.ARM64 (writable)
variable {i j k n : Nat} {m l : Memory} {q : Bool} {v : State} {x : Address}

def enterLog (base : Address) (s : State) : List Event :=
  [⟨base+292,4,[]⟩,⟨base+296,4,[(.write,loc s 158,1)]⟩,⟨base+300,4,[]⟩,
   ⟨base+304,4,[(.write,loc s 159,1)]⟩,⟨base+308,4,[]⟩,⟨base+312,4,[]⟩,⟨base+316,4,[]⟩]

theorem enter (e : Entry base delta s) (h : Long base s t) :
    ∃ u, Path base delta t (enterLog base s) u ∧ Entered s u base delta := by
  have pc73 : t.pc = offset base (4*73) := h.pc
  have s73 := h.stable
  have p73 := one (s:=t) (k:=73) (s73.code e) (by decide) pc73 h.live (dec73 e)
    (op73_eq _ _)
  let z74 := op73 t
  have pc74 : z74.pc = offset base (4*74) := stepPC (v:=t) (i:=73) pc73 rfl
  have sp74 : z74.sp = buf s := h.sp
  have p74 := one (s:=z74) (k:=74) (s73.code e) (by decide) pc74 h.live (dec74 e)
    (op74_eq _ _ (bufAlign e sp74) (by rw [sp74];exact s73.grant e (i:=158) (by decide)))
  let z75 := op74 z74
  have pc75 : z75.pc = offset base (4*75) := stepPC (v:=z74) (i:=74) pc74 rfl
  have m75 : z75.mem = z74.mem.write8 (loc s 158) 18 := by
    change z74.mem.write8 (z74.sp+158) _ = _
    rw [sp74];rfl
  have s75 : Stable s z75.mem := by rw [m75];exact s73.byte e (by decide) _
  have p75 := one (s:=z75) (k:=75) (s75.code e) (by decide) pc75 h.live (dec75 e)
    (op75_eq _ _)
  let z76 := op75 z75
  have pc76 : z76.pc = offset base (4*76) := stepPC (v:=z75) (i:=75) pc75 rfl
  have sp76 : z76.sp = buf s := h.sp
  have p76 := one (s:=z76) (k:=76) (s75.code e) (by decide) pc76 h.live (dec76 e)
    (op76_eq _ _ (bufAlign e sp76) (by rw [sp76];exact s75.grant e (i:=159) (by decide)))
  let z77 := op76 z76
  have pc77 : z77.pc = offset base (4*77) := stepPC (v:=z76) (i:=76) pc76 rfl
  have m77 : z77.mem = z76.mem.write8 (loc s 159) 32 := by
    change z76.mem.write8 (z76.sp+159) _ = _
    rw [sp76];rfl
  have s77 : Stable s z77.mem := by rw [m77];exact s75.byte e (by decide) _
  have p77 := one (s:=z77) (k:=77) (s77.code e) (by decide) pc77 h.live (dec77 e)
    (op77_eq _ _)
  let z78 := op77 z77
  have pc78 : z78.pc = offset base (4*78) := stepPC (v:=z77) (i:=77) pc77 rfl
  have p78 := one (s:=z78) (k:=78) (s77.code e) (by decide) pc78 h.live (dec78 e)
    (op78_eq _ _)
  let z79 := op78 z78
  have pc79 : z79.pc = offset base (4*79) := stepPC (v:=z78) (i:=78) pc78 rfl
  have p79 := one (s:=z79) (k:=79) (s77.code e) (by decide) pc79 h.live (dec79 e)
    (op79_eq _ _ _)
  let z80 := op79 delta z79
  have path := p73.trans (p74.trans (p75.trans (p76.trans (p77.trans (p78.trans p79)))))
  simp only [observe,sp74,sp76] at path
  have data : Marked s z80.mem := by
    change Marked s z77.mem
    rw [m77,show z76.mem = z75.mem from rfl,m75]
    exact markedOk (t:=t) e h
  refine ⟨z80,path,?_,h.live,h.sp,?_,?_,?_,h.bp,data.stable,data.headers,data.data,data.tag⟩
  · change z79.pc+delta = _
    rw [pc79];rfl
  · change z79.pc+4 = _
    rw [pc79,offset,BitVec.add_assoc];rfl
  · exact h.sp
  · change t.sp+160 = _
    rw [h.sp];rfl

end Quic.PeerIDOk.ARM64
