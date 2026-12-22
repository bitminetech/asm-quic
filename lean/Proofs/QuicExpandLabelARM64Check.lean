import Proofs.QuicExpandLabelARM64Leaf

namespace Quic.ExpandLabel.ARM64
open Quic.HkdfExtract
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src dst : Address} {l : Memory}

variable {pc : Nat} {start : State}

def both (dst src : Address) := ((dst ||| src) &&& 7#64 == 0)

structure Armed (base : Address) (s t : State) (src dst : Address) (n pc : Nat) : Prop where
  atSite : At base s t (4*pc)
  source : reg t 1 = src
  dest : reg t 0 = dst
  amount : t.mem.read64 (spot s 1392) = BitVec.ofNat 64 n
  last : t.mem.read64 (spot s 1400) = atByte dst n

theorem Stable.next (h : Stable s m) (e : Entry os base s) (d : Changed s i k m l)
    (fit : i < 1408) (hi : i+k ≤ 1408) (sep : i+k ≤ 1296 ∨ 1392 ≤ i) : Stable s l := by
  refine ⟨h.keep.trans d.keep,?_⟩
  intro p hp
  refine Eq.trans ?_ (h.frame p hp)
  apply d.cells
  rcases hp with free | spill
  · exact fun hit => e.off.mp free.1 (e.stack.sub (i:=i) (j:=k) fit hi _ hit)
  · rw [within,e.stack.index fit,e.low]
    have := e.room
    omega

theorem at42 (w : Bool) (site : pc = 42 ∨ pc = 67 ∨ pc = 112) :
    Arm64.decode (words w)[pc+0]! = some (.str .X64 (.gpr 2) (.Offset .sp 560)) := by
  rcases site with rfl|rfl|rfl
  · exact dec42 w
  · exact dec67 w
  · exact dec112 w

theorem at43 (w : Bool) (site : pc = 42 ∨ pc = 67 ∨ pc = 112) :
    Arm64.decode (words w)[pc+1]! = some (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) := by
  rcases site with rfl|rfl|rfl
  · exact dec43 w
  · exact dec68 w
  · exact dec113 w

theorem at44 (w : Bool) (site : pc = 42 ∨ pc = 67 ∨ pc = 112) :
    Arm64.decode (words w)[pc+2]! = some (.str .X64 (.gpr 2) (.Offset .sp 568)) := by
  rcases site with rfl|rfl|rfl
  · exact dec44 w
  · exact dec69 w
  · exact dec114 w

theorem at45 (w : Bool) (site : pc = 42 ∨ pc = 67 ∨ pc = 112) :
    Arm64.decode (words w)[pc+3]! = some (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) := by
  rcases site with rfl|rfl|rfl
  · exact dec45 w
  · exact dec70 w
  · exact dec115 w

theorem at46 (w : Bool) (site : pc = 42 ∨ pc = 67 ∨ pc = 112) :
    Arm64.decode (words w)[pc+4]! = some (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) := by
  rcases site with rfl|rfl|rfl
  · exact dec46 w
  · exact dec71 w
  · exact dec116 w

theorem at47 (w : Bool) (site : pc = 42 ∨ pc = 67 ∨ pc = 112) :
    Arm64.decode (words w)[pc+5]! = some (.bCond .NE 20) := by
  rcases site with rfl|rfl|rfl
  · exact dec47 w
  · exact dec72 w
  · exact dec117 w

theorem at48 (w : Bool) (site : pc = 42 ∨ pc = 67 ∨ pc = 112) :
    Arm64.decode (words w)[pc+6]! = some (.addSubImm .W64 .ADD (.gpr 2) .sp 560 false) := by
  rcases site with rfl|rfl|rfl
  · exact dec48 w
  · exact dec73 w
  · exact dec118 w

theorem at50 (w : Bool) (site : pc = 42 ∨ pc = 67 ∨ pc = 112) :
    Arm64.decode (words w)[pc+8]! = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 568)) := by
  rcases site with rfl|rfl|rfl
  · exact dec50 w
  · exact dec75 w
  · exact dec120 w

theorem at51 (w : Bool) (site : pc = 42 ∨ pc = 67 ∨ pc = 112) :
    Arm64.decode (words w)[pc+9]! = some (.b 52) := by
  rcases site with rfl|rfl|rfl
  · exact dec51 w
  · exact dec76 w
  · exact dec121 w

def checkLog (base sp : Address) (pc : Nat) : List Event :=
  [⟨atByte base (4*pc),4,[(.write,sp+560,8)]⟩,plain base (pc+1),
    ⟨atByte base (4*(pc+2)),4,[(.write,sp+568,8)]⟩,plain base (pc+3),plain base (pc+4),plain base (pc+5)]

theorem check (e : Entry os base s) (site : pc = 42 ∨ pc = 67 ∨ pc = 112)
    (h : At base s t (4*pc)) (a : reg t 0 = dst) (b : reg t 1 = src) (c : reg t 2 = BitVec.ofNat 64 n) :
    ∃ u, Path (win os) base t (checkLog base (work s) pc) u ∧
      Armed base s u src dst n (if both dst src then pc+6 else pc+10) ∧
      Held t u ∧ Changed s 1392 16 t.mem u.mem := by
  have ptr : t.sp+560 = spot s 1392 := by rw [h.sp];exact workAdd s 560
  have grant : t.mem.canWrite (t.sp+560) 8 = true := by
    rw [ptr]
    exact (writable h.fixed.keep _ _).trans (e.stackWrite 1392 8 (by decide))
  have p := one (s:=t) (k:=pc+0) (h.fixed.code e) (by omega) h.pc h.live (at42 (win os) site)
    (op42_eq _ _ (workAlign e h.sp) grant)
  let v := op42 t
  have mem : v.mem = t.mem.write64 (spot s 1392) (BitVec.ofNat 64 n) := by
    rw [← ptr,← c];rfl
  have d : Changed s 1392 8 t.mem v.mem := by rw [mem];exact stored e _ _ (by decide)
  have r := h.fixed.next e d (by decide) (by decide) (by decide)
  have pc1 : v.pc = atByte base (4*(pc+1)) := stepPC h.pc
  have p1 := one (s:=v) (k:=pc+1) (r.code e) (by omega) pc1 h.live (at43 (win os) site) (op43_eq _ _)
  let w := op43 v
  have pc2 : w.pc = atByte base (4*(pc+2)) := stepPC pc1
  have ptr2 : w.sp+568 = spot s 1400 := by change t.sp+568 = _;rw [h.sp];exact workAdd s 568
  have grant2 : w.mem.canWrite (w.sp+568) 8 = true := by
    rw [ptr2];exact (writable r.keep _ _).trans (e.stackWrite 1400 8 (by decide))
  have p2 := one (s:=w) (k:=pc+2) (r.code e) (by omega) pc2 h.live (at44 (win os) site)
    (op44_eq _ _ (workAlign e (show w.sp = work s from h.sp)) grant2)
  let y := op44 w
  have mem2 : y.mem = v.mem.write64 (spot s 1400) (atByte dst n) := by
    rw [← ptr2,← a,atByte,← c];rfl
  have d2 : Changed s 1400 8 v.mem y.mem := by rw [mem2];exact stored e _ _ (by decide)
  have r2 := r.next e d2 (by decide) (by decide) (by decide)
  have pc3 : y.pc = atByte base (4*(pc+3)) := stepPC pc2
  have p3 := one (s:=y) (k:=pc+3) (r2.code e) (by omega) pc3 h.live (at45 (win os) site) (op45_eq _ _)
  let z := op45 y
  have pc4 : z.pc = atByte base (4*(pc+4)) := stepPC pc3
  have p4 := one (s:=z) (k:=pc+4) (r2.code e) (by omega) pc4 h.live (at46 (win os) site) (op46_eq _ _)
  let q := op46 z
  have pc5 : q.pc = atByte base (4*(pc+5)) := stepPC pc4
  have p5 := one (s:=q) (k:=pc+5) (r2.code e) (by omega) pc5 h.live (at47 (win os) site) (op47_eq _ _)
  have branch : ConditionHolds .NE q.pstate = (!both dst src) := by
    change (!(both (reg t 0) (reg t 1))) = _
    rw [a,b]
  let out := {q with pc := atByte base (4*(if both dst src then pc+6 else pc+10))}
  have eq : op47 q = out := by
    unfold op47 out
    rw [branch,pc5]
    rcases site with rfl|rfl|rfl <;> cases both dst src <;> simp [atByte,BitVec.add_assoc] <;> rfl
  have path : Path (win os) base t (checkLog base (work s) pc) (op47 q) := by
    rw [← h.sp]
    rcases site with rfl|rfl|rfl <;> exact p.trans (p1.trans (p2.trans (p3.trans (p4.trans p5))))
  rw [eq] at path
  refine ⟨out,path,⟨⟨rfl,h.live,h.sp,r2⟩,b,a,?_,?_⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨d.keep.trans d2.keep,?_⟩⟩
  · change y.mem.read64 _ = _
    rw [wordKept e d2 (by decide) (by decide) (by decide),mem,word_roundtrip]
  · change y.mem.read64 _ = _
    rw [mem2,word_roundtrip]
  · intro p off
    change y.mem.cells p = _
    rw [d2.cells,d.cells]
    all_goals
      rw [within,e.stack.index (by decide)] at off ⊢
      omega

end Quic.ExpandLabel.ARM64
