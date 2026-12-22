import Proofs.QuicPeerIDOkARM64Counts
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

def argsLog (base : Address) (s : State) : List Event :=
  [⟨base+324,4,[]⟩,⟨base+328,4,[]⟩,⟨base+332,4,[]⟩,⟨base+336,4,[(.read,tls s+648,8)]⟩,
   ⟨base+340,4,[(.write,loc s 320,16)]⟩,⟨base+344,4,[]⟩,⟨base+348,4,[]⟩,
   ⟨base+352,4,[]⟩,⟨base+356,4,[]⟩]

theorem args (e : Entry base delta s) (h : Prepared base s t) :
    ∃ u, Path base delta t (argsLog base s) u ∧ Args base s u := by
  have pc81 : t.pc = offset base (4*81) := h.pc
  have p81 := one (s:=t) (k:=81) (h.stable.code e) (by decide) pc81 h.live (dec81 e)
    (op81_eq _ _)
  let z82 := op81 t
  have pc82 : z82.pc = offset base (4*82) := stepPC (v:=t) (i:=81) pc81 rfl
  have p82 := one (s:=z82) (k:=82) (h.stable.code e) (by decide) pc82 h.live (dec82 e)
    (op82_eq _ _)
  let z83 := op82 z82
  have pc83 : z83.pc = offset base (4*83) := stepPC (v:=z82) (i:=82) pc82 rfl
  have p83 := one (s:=z83) (k:=83) (h.stable.code e) (by decide) pc83 h.live (dec83 e)
    (op83_eq _ _)
  let z84 := op83 z83
  have pc84 : z84.pc = offset base (4*84) := stepPC (v:=z83) (i:=83) pc83 rfl
  have bp84 : reg z84 20 = tls s := h.bp
  have gr : z84.mem.canRead (reg z84 20+648) 8 = true := by
    rw [bp84];exact h.stable.keep.readable _ _ (e.tlsRead 648 8 (by decide))
  have p84 := one (s:=z84) (k:=84) (h.stable.code e) (by decide) pc84 h.live (dec84 e)
    (op84_eq _ _ gr)
  let z85 := op84 z84
  have pc85 : z85.pc = offset base (4*85) := stepPC (v:=z84) (i:=84) pc84 rfl
  have sp85 : z85.sp = buf s := h.sp
  have eq : z85.sp+320+8 = loc s 328 := by rw [sp85,BitVec.add_assoc];rfl
  have p85 := one (s:=z85) (k:=85) (h.stable.code e) (by decide) pc85 h.live (dec85 e)
    (op85_eq _ _ (bufAlign e sp85) (by rw [sp85];exact h.stable.grant e (i:=320) (by decide))
      (by rw [eq];exact h.stable.grant e (by decide)))
  let z86 := op85 z85
  have pc86 : z86.pc = offset base (4*86) := stepPC (v:=z85) (i:=85) pc85 rfl
  have val : reg z85 3 = BitVec.ofNat 64 (extent s) := by
    change t.mem.read64 (reg z84 20+648) = _
    rw [bp84,show tls s + 648 = offset (tls s) 648 from rfl,h.stable.tlsWord e 648 (by decide)]
    simp [extent,offset]
  have mem : z86.mem = argMem s t.mem := by
    change (t.mem.write64 (z85.sp+320) (reg z85 1)).write64 (z85.sp+320+8) (reg z85 3) = _
    rw [eq,sp85,val,show reg z85 1 = reg t 22 from rfl,h.len];rfl
  have vals : Counts s z86.mem := by rw [mem];exact counts e h
  have p86 := one (s:=z86) (k:=86) (vals.stable.code e) (by decide) pc86 h.live (dec86 e)
    (op86_eq _ _)
  let z87 := op86 z86
  have pc87 : z87.pc = offset base (4*87) := stepPC (v:=z86) (i:=86) pc86 rfl
  have p87 := one (s:=z87) (k:=87) (vals.stable.code e) (by decide) pc87 h.live (dec87 e)
    (op87_eq _ _)
  let z88 := op87 z87
  have pc88 : z88.pc = offset base (4*88) := stepPC (v:=z87) (i:=87) pc87 rfl
  have p88 := one (s:=z88) (k:=88) (vals.stable.code e) (by decide) pc88 h.live (dec88 e)
    (op88_eq _ _)
  let z89 := op88 z88
  have pc89 : z89.pc = offset base (4*89) := stepPC (v:=z88) (i:=88) pc88 rfl
  have p89 := one (s:=z89) (k:=89) (vals.stable.code e) (by decide) pc89 h.live (dec89 e)
    (op89_eq _ _)
  let z90 := op89 z89
  have log := p81.trans (p82.trans (p83.trans (p84.trans (p85.trans (p86.trans (p87.trans (p88.trans p89)))))))
  simp only [observe,bp84,sp85] at log
  refine ⟨z90,log,?_,h.live,h.sp,?_,?_,?_,?_,?_,?_,vals⟩
  · change z89.pc+(-2532) = _
    rw [pc89,offset,BitVec.add_assoc,comparePC,BitVec.sub_eq_add_neg];rfl
  · change t.sp+158 = _
    rw [h.sp];rfl
  · change t.sp+320 = _
    rw [h.sp];rfl
  · change reg t 20+656 = _
    rw [h.bp];rfl
  · change t.sp+328 = _
    rw [h.sp];rfl
  · change t.sp+336 = _
    rw [h.sp];rfl
  · change z89.pc+4 = _
    rw [pc89,offset,BitVec.add_assoc];rfl

end Quic.PeerIDOk.ARM64
