import Proofs.QuicOnClientHelloRISCV64KeySelectSites

noncomputable section
namespace Quic.OnClientHello.RISCV64.Inner
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

variable {payload : Wire} {tag off : Nat}

def saveFirstLog (b : Buffers) : List Event :=
  [⟨address b.entry 1114,fetchWidth (address b.entry 1114) 1114,[]⟩,
   ⟨address b.entry 1116,fetchWidth (address b.entry 1116) 1116,[]⟩,
   ⟨address b.entry 1118,fetchWidth (address b.entry 1118) 1118,[]⟩,
   ⟨address b.entry 1122,fetchWidth (address b.entry 1122) 1122,[]⟩]

theorem saveFirstScope (e : Loaded l a) : Scoped .linuxRV a.b (saveFirstLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1114)
    (by change 1114 + _ ≤ 1482;have := (fw 1114).2;omega) (fw 1114).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1116)
    (by change 1116 + _ ≤ 1482;have := (fw 1116).2;omega) (fw 1116).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1118)
    (by change 1118 + _ ≤ 1482;have := (fw 1118).2;omega) (fw 1118).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1122)
    (by change 1122 + _ ≤ 1482;have := (fw 1122).2;omega) (fw 1122).1 noAccess) ?_
  exact .empty

theorem saveFirst (e : Loaded l a) (c : Children RAMMachine)
    (h : GroupAt l a s 1114 cur last payload xs ys q mark tag)
    (pos : cur = a.b.start + BitVec.ofNat 64 off) :
    ∃ t, Route engine .linuxRV a.b c ((saveFirstLog a.b).map Observation.step) s t ∧
      KeyAt l a t 1152 cur last payload xs ys (selectKey q tag off payload.length) mark := by
  have data := h.data
  have g := data.scan
  have f := g.exit
  obtain ⟨r0,p1⟩ := one_add e f.pc (lhs := 0) (rhs := 10) (dst := 22) (by decide +kernel)
    (inst1114 s (e.controls _ f.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall]) 0 _ rfl data.start rfl
  rw [show (0 : Address) + cur = cur by simp] at r0 p1
  let u := regStep l.actualEntry 1114 s 22 cur
  change At (a := a) l u 1116 at p1
  have w5 : HasWord u 5 (BitVec.ofNat 64 tag) := h.code.regKeep (by decide)
  have key : HasWord u 22 cur := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 5) (dst := 24) (by decide +kernel)
    (inst1116 u (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall]) 0 _ rfl w5 rfl
  rw [show (0 : Address) + BitVec.ofNat 64 tag = BitVec.ofNat 64 tag by simp] at r1 p2
  let v := regStep l.actualEntry 1116 u 24 (BitVec.ofNat 64 tag)
  change At (a := a) l v 1118 at p2
  have group : HasWord v 24 (BitVec.ofNat 64 tag) := word_set (validReg _ (by decide)) _
  have old : HasWord v 21 (indicators q) := (g.flags.regKeep (by decide)).regKeep (by decide)
  obtain ⟨r2,p3⟩ := one_ori e p2 (src := 21) (dst := 21)
    (by decide +kernel) (inst1118 v (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) _ old 128 rfl
  let w := regStep l.actualEntry 1118 v 21 (indicators q ||| 128)
  change At (a := a) l w 1122 at p3
  obtain ⟨r3,p4⟩ := one_jal e p3 (dest := 1152) (by decide +kernel)
    (inst1122 w (e.controls _ p3.frame).2.1) 30 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1114) 1114 s,observe (address l.actualEntry 1116) 1116 u,
      observe (address l.actualEntry 1118) 1118 v,observe (address l.actualEntry 1122) 1122 w] =
      saveFirstLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append (r1.path.append (r2.path.append r3.path))
  change Path engine .linuxRV a.b [_,_,_,_] s _ at path
  rw [events] at path
  have keep {i : Nat} {val : Address} (held : HasWord s i val)
      (allowed : xreg i ≠ xreg 22 ∧ xreg i ≠ xreg 24 ∧ xreg i ≠ xreg 21) :
      HasWord w i val :=
    ((held.regKeep allowed.1).regKeep allowed.2.1).regKeep allowed.2.2
  have flags : HasWord w 21 (indicators (selectKey q tag off payload.length)) := by
    rw [selectedFlags];exact word_set (validReg _ (by decide)) _
  have ptr : HasWord w 22 (chosenKey a.b (selectKey q tag off payload.length)) := by
    change HasWord w 22 (a.b.start + BitVec.ofNat 64 off)
    rw [← pos]
    exact (key.regKeep (by decide)).regKeep (by decide)
  have live : ScanAt l a w 1122 (selectKey q tag off payload.length) mark :=
    ⟨⟨p3,keep f.sp (by decide),f.bank⟩,g.outside,g.deferred,keep g.conn (by decide),
      keep g.limit (by decide),keep g.work (by decide),keep g.tls (by decide),keep g.base (by decide),
      ptr,group.regKeep (by decide),flags,g.params⟩
  exact ⟨_,.block path (saveFirstScope e),live.jump p4,data.input,
    (keep data.start (by decide)).jump,
    (keep data.size (by decide)).jump,
    (keep data.limit (by decide)).jump,
    (keep data.endPtr (by decide)).jump,
    (keep data.next (by decide)).jump,data.bound⟩

def saveSecondLog (b : Buffers) : List Event :=
  [⟨address b.entry 1144,fetchWidth (address b.entry 1144) 1144,[]⟩,
   ⟨address b.entry 1146,fetchWidth (address b.entry 1146) 1146,[]⟩,
   ⟨address b.entry 1148,fetchWidth (address b.entry 1148) 1148,[]⟩]

theorem saveSecondScope (e : Loaded l a) : Scoped .linuxRV a.b (saveSecondLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1144)
    (by change 1144 + _ ≤ 1482;have := (fw 1144).2;omega) (fw 1144).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1146)
    (by change 1146 + _ ≤ 1482;have := (fw 1146).2;omega) (fw 1146).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1148)
    (by change 1148 + _ ≤ 1482;have := (fw 1148).2;omega) (fw 1148).1 noAccess) ?_
  exact .empty

theorem saveSecond (e : Loaded l a) (c : Children RAMMachine)
    (h : GroupAt l a s 1144 cur last payload xs ys q mark tag)
    (pos : cur = a.b.start + BitVec.ofNat 64 off) :
    ∃ t, Route engine .linuxRV a.b c ((saveSecondLog a.b).map Observation.step) s t ∧
      KeyAt l a t 1152 cur last payload xs ys (selectKey q tag off payload.length) mark := by
  have data := h.data
  have g := data.scan
  have f := g.exit
  obtain ⟨r0,p1⟩ := one_add e f.pc (lhs := 0) (rhs := 10) (dst := 22) (by decide +kernel)
    (inst1144 s (e.controls _ f.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall]) 0 _ rfl data.start rfl
  rw [show (0 : Address) + cur = cur by simp] at r0 p1
  let u := regStep l.actualEntry 1144 s 22 cur
  change At (a := a) l u 1146 at p1
  have w5 : HasWord u 5 (BitVec.ofNat 64 tag) := h.code.regKeep (by decide)
  have key : HasWord u 22 cur := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 5) (dst := 24) (by decide +kernel)
    (inst1146 u (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall]) 0 _ rfl w5 rfl
  rw [show (0 : Address) + BitVec.ofNat 64 tag = BitVec.ofNat 64 tag by simp] at r1 p2
  let v := regStep l.actualEntry 1146 u 24 (BitVec.ofNat 64 tag)
  change At (a := a) l v 1148 at p2
  have group : HasWord v 24 (BitVec.ofNat 64 tag) := word_set (validReg _ (by decide)) _
  have old : HasWord v 21 (indicators q) := (g.flags.regKeep (by decide)).regKeep (by decide)
  obtain ⟨r2,p3⟩ := one_ori e p2 (src := 21) (dst := 21)
    (by decide +kernel) (inst1148 v (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) _ old 128 rfl
  let w := regStep l.actualEntry 1148 v 21 (indicators q ||| 128)
  change At (a := a) l w 1152 at p3
  have events : [observe (address l.actualEntry 1144) 1144 s,observe (address l.actualEntry 1146) 1146 u,
      observe (address l.actualEntry 1148) 1148 v] =
      saveSecondLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append (r1.path.append r2.path)
  change Path engine .linuxRV a.b [_,_,_] s _ at path
  rw [events] at path
  have keep {i : Nat} {val : Address} (held : HasWord s i val)
      (allowed : xreg i ≠ xreg 22 ∧ xreg i ≠ xreg 24 ∧ xreg i ≠ xreg 21) :
      HasWord w i val :=
    ((held.regKeep allowed.1).regKeep allowed.2.1).regKeep allowed.2.2
  have flags : HasWord w 21 (indicators (selectKey q tag off payload.length)) := by
    rw [selectedFlags];exact word_set (validReg _ (by decide)) _
  have ptr : HasWord w 22 (chosenKey a.b (selectKey q tag off payload.length)) := by
    change HasWord w 22 (a.b.start + BitVec.ofNat 64 off)
    rw [← pos]
    exact (key.regKeep (by decide)).regKeep (by decide)
  have live : ScanAt l a w 1152 (selectKey q tag off payload.length) mark :=
    ⟨⟨p3,keep f.sp (by decide),f.bank⟩,g.outside,g.deferred,keep g.conn (by decide),
      keep g.limit (by decide),keep g.work (by decide),keep g.tls (by decide),keep g.base (by decide),
      ptr,group.regKeep (by decide),flags,g.params⟩
  exact ⟨_,.block path (saveSecondScope e),live,data.input,
    (keep data.start (by decide)),
    (keep data.size (by decide)),
    (keep data.limit (by decide)),
    (keep data.endPtr (by decide)),
    (keep data.next (by decide)),data.bound⟩

end Quic.OnClientHello.RISCV64.Inner
