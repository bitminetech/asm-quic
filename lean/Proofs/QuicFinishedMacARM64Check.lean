import Proofs.QuicFinishedMacARM64Keep

namespace Quic.FinishedMac.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta Header inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


variable {delta : Address}

def storeLog (base : Address) (s : State) : List Event :=
  [⟨base+148,4,[]⟩,
   ⟨base+152,4,[]⟩,
   ⟨base+156,4,[]⟩,
   ⟨base+160,4,[(.write,work s+368,8)]⟩,
   ⟨base+164,4,[]⟩,
   ⟨base+168,4,[(.write,work s+376,8)]⟩]

structure SetUp (base : Address) (s t : State) : Prop extends Ready base s t 172 where
  src : reg t 1 = tls s+616
  dest : reg t 0 = spot s 1488
  amount : t.mem.read64 (spot s 1776) = 32

theorem store (e : Entry os base s) (h : Ready base s t 148) :
    ∃ u, Path (win os) base t (storeLog base s) u ∧ SetUp base s u := by
  let z37 := t
  have pc37 : z37.pc = base+148 := h.pc
  have sp := h.sp
  have f37 := h.data.stable
  have p37 := one (s:=z37) (k:=37) (f37.code e) (by decide) pc37 h.live (dec37 (win os))
    (op37_eq _ z37)
  let z38 := op37 z37
  have pc38 : z38.pc = base+152 := by
    change z37.pc+4 = _
    rw [pc37,BitVec.add_assoc];rfl
  have p38 := one (s:=z38) (k:=38) (f37.code e) (by decide) pc38 h.live (dec38 (win os))
    (op38_eq _ z38)
  let z39 := op38 z38
  have pc39 : z39.pc = base+156 := by
    change z38.pc+4 = _
    rw [pc38,BitVec.add_assoc];rfl
  have p39 := one (s:=z39) (k:=39) (f37.code e) (by decide) pc39 h.live (dec39 (win os))
    (op39_eq _ z39)
  let z40 := op39 z39
  have pc40 : z40.pc = base+160 := by
    change z39.pc+4 = _
    rw [pc39,BitVec.add_assoc];rfl
  have sp40 : z40.sp = work s := sp
  have a40 : z40.sp+368 = spot s 1776 := by
    rw [sp40];exact workAdd s 368
  have g40 : z40.mem.canWrite (z40.sp+368) 8 = true := by
    rw [a40];exact f37.permit e (by decide)
  have p40 := one (s:=z40) (k:=40) (f37.code e) (by decide) pc40 h.live (dec40 (win os))
    (op40_eq _ z40 (workAlign e sp40) g40)
  change Path (win os) base z40 [⟨base+160,4,[(.write,z40.sp+368,8)]⟩] _ at p40
  rw [sp40] at p40
  let z41 := op40 z40
  have pc41 : z41.pc = base+164 := by
    change z40.pc+4 = _
    rw [pc40,BitVec.add_assoc];rfl
  have mem41 : z41.mem = z37.mem.write64 (spot s 1776) (32) := by
    rw [← a40];rfl
  have d41 : Changed s 1776 8 z37.mem z41.mem := by
    rw [mem41];exact stored e _ _ (by decide)
  have f41 : Stable s z41.mem := f37.next e d41 (by decide) (by decide) (by decide)
  have p41 := one (s:=z41) (k:=41) (f41.code e) (by decide) pc41 h.live (dec41 (win os))
    (op41_eq _ z41)
  let z42 := op41 z41
  have pc42 : z42.pc = base+168 := by
    change z41.pc+4 = _
    rw [pc41,BitVec.add_assoc];rfl
  have sp42 : z42.sp = work s := sp
  have a42 : z42.sp+376 = spot s 1784 := by
    rw [sp42];exact workAdd s 376
  have g42 : z42.mem.canWrite (z42.sp+376) 8 = true := by
    rw [a42];exact f41.permit e (by decide)
  have p42 := one (s:=z42) (k:=42) (f41.code e) (by decide) pc42 h.live (dec42 (win os))
    (op42_eq _ z42 (workAlign e sp42) g42)
  change Path (win os) base z42 [⟨base+168,4,[(.write,z42.sp+376,8)]⟩] _ at p42
  rw [sp42] at p42
  let z43 := op42 z42
  have pc43 : z43.pc = base+172 := by
    change z42.pc+4 = _
    rw [pc42,BitVec.add_assoc];rfl
  have mem43 : z43.mem = z42.mem.write64 (spot s 1784) ((reg z42 2).setWidth 64) := by
    exact congrArg (fun p => z42.mem.write64 p ((reg z42 2).setWidth 64)) a42
  have d43 : Changed s 1784 8 z41.mem z43.mem := by
    rw [mem43];exact stored e _ _ (by decide)
  have data := (h.data.keep e d41 (by decide) (by decide) (by decide)).keep e d43
    (by decide) (by decide) (by decide)
  refine ⟨z43,p37.trans (p38.trans (p39.trans (p40.trans (p41.trans p42)))),
    ⟨pc43,h.live,h.sp,h.dst,h.tlsPtr,data⟩,?_,?_,?_⟩
  · change reg t 20+616 = _
    rw [h.tlsPtr]
  · change t.sp+80 = _
    rw [sp];exact workAdd s 80
  · rw [wordKept e d43 (by decide) (by decide) (by decide),mem41,word_roundtrip]

structure Armed (base : Address) (s t : State) : Prop extends Ready base s t 184 where
  src : reg t 1 = tls s+616
  dest : reg t 0 = spot s 1488
  amount : t.mem.read64 (spot s 1776) = 32


def alignLog (base : Address) : List Event :=
  [⟨base+172,4,[]⟩,⟨base+176,4,[]⟩,⟨base+180,4,[]⟩]

def checkLog (base : Address) (s : State) := storeLog base s ++ alignLog base

theorem branch (e : Entry os base s) (h : SetUp base s t) :
    ∃ u, Path (win os) base t (alignLog base) u ∧ Armed base s u := by
  let z43 := t
  have pc43 : z43.pc = base+172 := h.pc
  have f43 := h.data.stable
  have p43 := one (s:=z43) (k:=43) (f43.code e) (by decide) pc43 h.live (dec43 (win os))
    (op43_eq _ z43)
  let z44 := op43 z43
  have pc44 : z44.pc = base+176 := by
    change z43.pc+4 = _
    rw [pc43,BitVec.add_assoc];rfl
  have p44 := one (s:=z44) (k:=44) (f43.code e) (by decide) pc44 h.live (dec44 (win os))
    (op44_eq _ z44)
  let z45 := op44 z44
  have pc45 : z45.pc = base+180 := by
    change z44.pc+4 = _
    rw [pc44,BitVec.add_assoc];rfl
  have p45 := one (s:=z45) (k:=45) (f43.code e) (by decide) pc45 h.live (dec45 (win os))
    (op45_eq _ z45)
  let z46 := op45 z45
  have src : reg z45 1 = tls s+616 := h.src
  have dst : reg z45 0 = spot s 1488 := h.dest
  have branch : ConditionHolds .NE z45.pstate = false := by
    have msk : reg z44 2 = reg z45 0 ||| reg z45 1 := rfl
    change (!(reg z44 2 &&& 7#64 == 0)) = _
    rw [msk,src,dst,e.alignedPair];rfl
  let out := {z45 with pc := base+184}
  have eq : z46 = out := by
    unfold z46 op45 out
    rw [branch,if_neg (by decide),pc45,BitVec.add_assoc];rfl
  have run : Path (win os) base t (alignLog base) z46 := p43.trans (p44.trans p45)
  rw [eq] at run
  exact ⟨out,run,⟨rfl,h.live,h.sp,h.dst,h.tlsPtr,h.data⟩,src,dst,h.amount⟩

theorem check (e : Entry os base s) (h : Ready base s t 148) :
    ∃ u, Path (win os) base t (checkLog base s) u ∧ Armed base s u := by
  obtain ⟨x,a,hx⟩ := store e h
  obtain ⟨y,b,hy⟩ := branch e hx
  exact ⟨y,a.trans b,hy⟩

end Quic.FinishedMac.ARM64
