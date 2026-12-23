import Proofs.QuicSendVNAlign
import Proofs.QuicInitialInstallARM64Scratch
namespace Quic.InitialInstall.ARM64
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



open Quic.InstallKeys (Direction)
open Quic.InstallKeys.ARM64 (wordRead)
variable {d : Direction} {done : List UInt8}


structure Armed (base : Address) (s t : State) (done : List UInt8) (d : Direction) (off : Nat) : Prop
    extends Held base s t done where
  pc : t.pc = base + BitVec.ofNat 64 off
  src : reg t 1 = source base s d
  dest : reg t 0 = target base s d
  amount : t.mem.read64 (spot s 2096) = 48

def rxAlignLog (base : Address) : List Event :=
  [⟨base+88,4,[]⟩,⟨base+92,4,[]⟩,⟨base+96,4,[]⟩]


theorem rxBranch (e : Entry os base s) (h : Armed base s t done d 88)
    (al : (target base s d ||| source base s d) &&& 7#64 = 0) :
    ∃ u, Path (win os) base t (rxAlignLog base) u ∧ Armed base s u done d 100 ∧ u.mem = t.mem := by
  let z22 := t
  have pc22 : z22.pc = base+88 := h.pc
  have f22 := h.stable
  have p22 := one (s:=z22) (k:=22) (f22.code e) (by decide) pc22 h.live (dec22 (win os))
    (op22_eq _ z22)
  let z23 := op22 z22
  have pc23 : z23.pc = base+92 := by
    change z22.pc+4 = _
    rw [pc22,BitVec.add_assoc];rfl
  have p23 := one (s:=z23) (k:=23) (f22.code e) (by decide) pc23 h.live (dec23 (win os))
    (op23_eq _ z23)
  let z24 := op23 z23
  have pc24 : z24.pc = base+96 := by
    change z23.pc+4 = _
    rw [pc23,BitVec.add_assoc];rfl
  have p24 := one (s:=z24) (k:=24) (f22.code e) (by decide) pc24 h.live (dec24 (win os))
    (op24_eq _ z24)
  let z25 := op24 z24
  have sr : reg z24 1 = source base s d := h.src
  have dst : reg z24 0 = target base s d := h.dest
  have branch : ConditionHolds .NE z24.pstate = false := by
    have msk : reg z23 2 = reg z24 0 ||| reg z24 1 := rfl
    change (!(reg z23 2 &&& 7#64 == 0)) = _
    rw [msk,sr,dst,al];rfl
  let out := {z24 with pc := base+100}
  have eq : z25 = out := by
    unfold z25 op24 out
    rw [branch,if_neg (by decide),pc24,BitVec.add_assoc];rfl
  have run : Path (win os) base t (rxAlignLog base) z25 := p22.trans (p23.trans p24)
  rw [eq] at run
  exact ⟨out,run,⟨⟨h.data,h.live,h.stable,h.sp,h.conn,h.space,h.client,h.server⟩,rfl,sr,dst,h.amount⟩,rfl⟩

def rxSetup (base : Address) : List Event := [⟨base+100,4,[]⟩,⟨base+104,4,[]⟩]

theorem Armed.rxStart (h : Armed base s t done d 100) (e : Entry os base s) :
    ∃ u, Path (win os) base t (rxSetup base) u ∧ ForCopy base s u done d 108 ∧ u.mem = t.mem := by
  let z25 := t
  have code := h.stable.code e
  have pc25 : z25.pc = base+100 := h.pc
  have p25 := one (s:=z25) (k:=25) code (by decide) pc25 h.live (dec25 (win os))
    (op25_eq _ z25)
  let z26 := op25 z25
  have pc26 : z26.pc = base+104 := by
    change z25.pc+4 = _
    rw [pc25,BitVec.add_assoc];rfl
  have p26 := one (s:=z26) (k:=26) code (by decide) pc26 h.live (dec26 (win os))
    (op26_eq _ z26)
  let z27 := op26 z26
  refine ⟨z27,p25.trans p26,⟨⟨h.data,h.live,h.stable,h.sp,h.conn,h.space,h.client,h.server⟩,?_,?_,h.dest,h.src,?_,h.amount⟩,rfl⟩
  · change z26.pc+(-52312) = _
    rw [pc26,copyPC,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl
  · change z26.pc+4 = _
    rw [pc26,BitVec.add_assoc];rfl
  · change t.sp+192 = _
    rw [h.sp];exact plus _ 1904 192

def txAlignLog (base : Address) : List Event :=
  [⟨base+196,4,[]⟩,⟨base+200,4,[]⟩,⟨base+204,4,[]⟩]


theorem txBranch (e : Entry os base s) (h : Armed base s t done d 196)
    (al : (target base s d ||| source base s d) &&& 7#64 = 0) :
    ∃ u, Path (win os) base t (txAlignLog base) u ∧ Armed base s u done d 208 ∧ u.mem = t.mem := by
  let z49 := t
  have pc49 : z49.pc = base+196 := h.pc
  have f49 := h.stable
  have p49 := one (s:=z49) (k:=49) (f49.code e) (by decide) pc49 h.live (dec49 (win os))
    (op49_eq _ z49)
  let z50 := op49 z49
  have pc50 : z50.pc = base+200 := by
    change z49.pc+4 = _
    rw [pc49,BitVec.add_assoc];rfl
  have p50 := one (s:=z50) (k:=50) (f49.code e) (by decide) pc50 h.live (dec50 (win os))
    (op50_eq _ z50)
  let z51 := op50 z50
  have pc51 : z51.pc = base+204 := by
    change z50.pc+4 = _
    rw [pc50,BitVec.add_assoc];rfl
  have p51 := one (s:=z51) (k:=51) (f49.code e) (by decide) pc51 h.live (dec51 (win os))
    (op51_eq _ z51)
  let z52 := op51 z51
  have sr : reg z51 1 = source base s d := h.src
  have dst : reg z51 0 = target base s d := h.dest
  have branch : ConditionHolds .NE z51.pstate = false := by
    have msk : reg z50 2 = reg z51 0 ||| reg z51 1 := rfl
    change (!(reg z50 2 &&& 7#64 == 0)) = _
    rw [msk,sr,dst,al];rfl
  let out := {z51 with pc := base+208}
  have eq : z52 = out := by
    unfold z52 op51 out
    rw [branch,if_neg (by decide),pc51,BitVec.add_assoc];rfl
  have run : Path (win os) base t (txAlignLog base) z52 := p49.trans (p50.trans p51)
  rw [eq] at run
  exact ⟨out,run,⟨⟨h.data,h.live,h.stable,h.sp,h.conn,h.space,h.client,h.server⟩,rfl,sr,dst,h.amount⟩,rfl⟩

def txSetup (base : Address) : List Event := [⟨base+208,4,[]⟩,⟨base+212,4,[]⟩]

theorem Armed.txStart (h : Armed base s t done d 208) (e : Entry os base s) :
    ∃ u, Path (win os) base t (txSetup base) u ∧ ForCopy base s u done d 216 ∧ u.mem = t.mem := by
  let z52 := t
  have code := h.stable.code e
  have pc52 : z52.pc = base+208 := h.pc
  have p52 := one (s:=z52) (k:=52) code (by decide) pc52 h.live (dec52 (win os))
    (op52_eq _ z52)
  let z53 := op52 z52
  have pc53 : z53.pc = base+212 := by
    change z52.pc+4 = _
    rw [pc52,BitVec.add_assoc];rfl
  have p53 := one (s:=z53) (k:=53) code (by decide) pc53 h.live (dec53 (win os))
    (op53_eq _ z53)
  let z54 := op53 z53
  refine ⟨z54,p52.trans p53,⟨⟨h.data,h.live,h.stable,h.sp,h.conn,h.space,h.client,h.server⟩,?_,?_,h.dest,h.src,?_,h.amount⟩,rfl⟩
  · change z53.pc+(-52420) = _
    rw [pc53,copyPC,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl
  · change z53.pc+4 = _
    rw [pc53,BitVec.add_assoc];rfl
  · change t.sp+192 = _
    rw [h.sp];exact plus _ 1904 192

end Quic.InitialInstall.ARM64
