import Proofs.QuicInitialDeriveARM64Copy

namespace Quic.InitialDerive.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


structure Armed (base : Address) (s t : State) (source : Address) (off k n : Nat) : Prop extends At base s t off where
  src : reg t 1 = source
  dest : reg t 0 = spot s k
  amount : t.mem.read64 (spot s 1888) = BitVec.ofNat 64 n

def saltAlignLog (base : Address) : List Event :=
  [⟨base+104,4,[]⟩,⟨base+108,4,[]⟩,⟨base+112,4,[]⟩]


theorem saltBranch (e : Entry os base s) (h : Armed base s t src 104 k n)
    (al : (spot s k ||| src) &&& 7#64 = 0) :
    ∃ u, Path (win os) base t (saltAlignLog base) u ∧ Armed base s u src 116 k n ∧ u.mem = t.mem := by
  let z26 := t
  have pc26 : z26.pc = base+104 := h.pc
  have f26 := h.fixed
  have p26 := one (s:=z26) (k:=26) (f26.code e) (by decide) pc26 h.live (dec26 (win os))
    (op26_eq _ z26)
  let z27 := op26 z26
  have pc27 : z27.pc = base+108 := by
    change z26.pc+4 = _
    rw [pc26,BitVec.add_assoc];rfl
  have p27 := one (s:=z27) (k:=27) (f26.code e) (by decide) pc27 h.live (dec27 (win os))
    (op27_eq _ z27)
  let z28 := op27 z27
  have pc28 : z28.pc = base+112 := by
    change z27.pc+4 = _
    rw [pc27,BitVec.add_assoc];rfl
  have p28 := one (s:=z28) (k:=28) (f26.code e) (by decide) pc28 h.live (dec28 (win os))
    (op28_eq _ z28)
  let z29 := op28 z28
  have sr : reg z28 1 = src := h.src
  have dst : reg z28 0 = spot s k := h.dest
  have branch : ConditionHolds .NE z28.pstate = false := by
    have msk : reg z27 2 = reg z28 0 ||| reg z28 1 := rfl
    change (!(reg z27 2 &&& 7#64 == 0)) = _
    rw [msk,sr,dst,al];rfl
  let out := {z28 with pc := base+116}
  have eq : z29 = out := by
    unfold z29 op28 out
    rw [branch,if_neg (by decide),pc28,BitVec.add_assoc];rfl
  have run : Path (win os) base t (saltAlignLog base) z29 := p26.trans (p27.trans p28)
  rw [eq] at run
  exact ⟨out,run,⟨⟨rfl,h.live,h.sp,h.size,h.dst,h.cid,h.fixed⟩,sr,dst,h.amount⟩,rfl⟩

def saltSetup (base : Address) : List Event := [⟨base+116,4,[]⟩,⟨base+120,4,[]⟩]

theorem Armed.saltStart (h : Armed base s t src 116 k n) (e : Entry os base s) :
    ∃ u, Path (win os) base t (saltSetup base) u ∧ ForCopy base s u src k n 124 ∧ u.mem = t.mem := by
  let z29 := t
  have code := h.fixed.code e
  have pc29 : z29.pc = base+116 := h.pc
  have p29 := one (s:=z29) (k:=29) code (by decide) pc29 h.live (dec29 (win os))
    (op29_eq _ z29)
  let z30 := op29 z29
  have pc30 : z30.pc = base+120 := by
    change z29.pc+4 = _
    rw [pc29,BitVec.add_assoc];rfl
  have p30 := one (s:=z30) (k:=30) code (by decide) pc30 h.live (dec30 (win os))
    (op30_eq _ z30)
  let z31 := op30 z30
  refine ⟨z31,p29.trans p30,⟨?_,h.live,h.sp,h.size,h.dst,h.cid,h.fixed,h.src,h.dest,h.amount,?_,?_⟩,rfl⟩
  · change z30.pc+(-3496) = _
    rw [pc30,copyPC,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl
  · change t.sp+384 = _
    rw [h.sp];exact workAdd s 384
  · change z30.pc+4 = _
    rw [pc30,BitVec.add_assoc];rfl

def cidAlignLog (base : Address) : List Event :=
  [⟨base+236,4,[]⟩,⟨base+240,4,[]⟩,⟨base+244,4,[]⟩]


theorem cidBranch (e : Entry os base s) (h : Armed base s t src 236 k n)
    (al : (spot s k ||| src) &&& 7#64 = 0) :
    ∃ u, Path (win os) base t (cidAlignLog base) u ∧ Armed base s u src 248 k n ∧ u.mem = t.mem := by
  let z59 := t
  have pc59 : z59.pc = base+236 := h.pc
  have f59 := h.fixed
  have p59 := one (s:=z59) (k:=59) (f59.code e) (by decide) pc59 h.live (dec59 (win os))
    (op59_eq _ z59)
  let z60 := op59 z59
  have pc60 : z60.pc = base+240 := by
    change z59.pc+4 = _
    rw [pc59,BitVec.add_assoc];rfl
  have p60 := one (s:=z60) (k:=60) (f59.code e) (by decide) pc60 h.live (dec60 (win os))
    (op60_eq _ z60)
  let z61 := op60 z60
  have pc61 : z61.pc = base+244 := by
    change z60.pc+4 = _
    rw [pc60,BitVec.add_assoc];rfl
  have p61 := one (s:=z61) (k:=61) (f59.code e) (by decide) pc61 h.live (dec61 (win os))
    (op61_eq _ z61)
  let z62 := op61 z61
  have sr : reg z61 1 = src := h.src
  have dst : reg z61 0 = spot s k := h.dest
  have branch : ConditionHolds .NE z61.pstate = false := by
    have msk : reg z60 2 = reg z61 0 ||| reg z61 1 := rfl
    change (!(reg z60 2 &&& 7#64 == 0)) = _
    rw [msk,sr,dst,al];rfl
  let out := {z61 with pc := base+248}
  have eq : z62 = out := by
    unfold z62 op61 out
    rw [branch,if_neg (by decide),pc61,BitVec.add_assoc];rfl
  have run : Path (win os) base t (cidAlignLog base) z62 := p59.trans (p60.trans p61)
  rw [eq] at run
  exact ⟨out,run,⟨⟨rfl,h.live,h.sp,h.size,h.dst,h.cid,h.fixed⟩,sr,dst,h.amount⟩,rfl⟩

def cidSetup (base : Address) : List Event := [⟨base+248,4,[]⟩,⟨base+252,4,[]⟩]

theorem Armed.cidStart (h : Armed base s t src 248 k n) (e : Entry os base s) :
    ∃ u, Path (win os) base t (cidSetup base) u ∧ ForCopy base s u src k n 256 ∧ u.mem = t.mem := by
  let z62 := t
  have code := h.fixed.code e
  have pc62 : z62.pc = base+248 := h.pc
  have p62 := one (s:=z62) (k:=62) code (by decide) pc62 h.live (dec62 (win os))
    (op62_eq _ z62)
  let z63 := op62 z62
  have pc63 : z63.pc = base+252 := by
    change z62.pc+4 = _
    rw [pc62,BitVec.add_assoc];rfl
  have p63 := one (s:=z63) (k:=63) code (by decide) pc63 h.live (dec63 (win os))
    (op63_eq _ z63)
  let z64 := op63 z63
  refine ⟨z64,p62.trans p63,⟨?_,h.live,h.sp,h.size,h.dst,h.cid,h.fixed,h.src,h.dest,h.amount,?_,?_⟩,rfl⟩
  · change z63.pc+(-3628) = _
    rw [pc63,copyPC,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl
  · change t.sp+384 = _
    rw [h.sp];exact workAdd s 384
  · change z63.pc+4 = _
    rw [pc63,BitVec.add_assoc];rfl

end Quic.InitialDerive.ARM64
