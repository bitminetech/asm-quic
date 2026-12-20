import Proofs.QuicOnClientHelloRISCV64MatchGateSites

noncomputable section
namespace Quic.OnClientHello.RISCV64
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
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

structure SizedAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat) (cur : Address)
    (payload xs : Wire) (q : Offers) (mark : Address) : Prop where
  loop : LoopAt l a s off (endOf cur payload) xs q mark
  input : Span a.b (bytes a s) cur (payload ++ xs)
  start : HasWord s 10 cur
  count : HasWord s 5 (BitVec.ofNat 64 payload.length)

namespace Sig

def matchSizeLog (b : Buffers) : List Event :=
  [⟨address b.entry 1156,fetchWidth (address b.entry 1156) 1156,[]⟩,
   ⟨address b.entry 1160,fetchWidth (address b.entry 1160) 1160,[]⟩,
   ⟨address b.entry 1164,fetchWidth (address b.entry 1164) 1164,[]⟩,
   ⟨address b.entry 1166,fetchWidth (address b.entry 1166) 1166,[]⟩,
   ⟨address b.entry 1168,fetchWidth (address b.entry 1168) 1168,[]⟩]

theorem matchSizeScope (e : Loaded l a) : Scoped .linuxRV a.b (matchSizeLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1156)
    (by change 1156 + _ ≤ 1482;have := (fw 1156).2;omega) (fw 1156).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1160)
    (by change 1160 + _ ≤ 1482;have := (fw 1160).2;omega) (fw 1160).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1164)
    (by change 1164 + _ ≤ 1482;have := (fw 1164).2;omega) (fw 1164).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1166)
    (by change 1166 + _ ≤ 1482;have := (fw 1166).2;omega) (fw 1166).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1168)
    (by change 1168 + _ ≤ 1482;have := (fw 1168).2;omega) (fw 1168).1 noAccess) ?_
  exact .empty

theorem matchSize (e : Loaded l a) (c : Children RAMMachine)
    (h : PayloadAt l a s 1156 cur payload xs q mark 13) :
    ∃ t, Route engine .linuxRV a.b c ((matchSizeLog a.b).map Observation.step) s t ∧
      SizedAt l a t (if 4080 < payload.length then 1412 else 1172) cur payload xs q mark := by
  have g := h.loop.scan
  have f := g.exit
  have dist : endOf cur payload - cur = BitVec.ofNat 64 payload.length := by
    rw [endOf,BitVec.add_comm,BitVec.add_sub_cancel]
  have len : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
    have := h.bound
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have ordered : ¬ (endOf cur payload).toNat < cur.toNat := by
    rw [h.input.endOf_nat];omega
  have order := one_bltu e f.pc (lhs := 19) (rhs := 10) (target := 1412)
    (by decide +kernel) (inst1156 s (e.controls _ f.pc.frame).2.2) 256 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) h.loop.cursor h.start rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [decide_eq_true_eq,if_neg ordered] at order
  let u := skipStep l.actualEntry 1156 s
  have p0 : At (a := a) l u 1160 := order.2
  have g0 : ScanAt l a u 1160 q mark := g.skip p0
  have lo : HasWord u 10 cur := h.start.skip
  have stop : HasWord u 19 (endOf cur payload) := h.loop.cursor.skip
  obtain ⟨r0,p1⟩ := one_sub e p0 (lhs := 19) (rhs := 10) (dst := 5)
    (by decide +kernel) (inst1160 u (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ stop lo rfl
  rw [dist] at r0 p1
  let v := regStep l.actualEntry 1160 u 5 (BitVec.ofNat 64 payload.length)
  change At (a := a) l v 1164 at p1
  have g1 : ScanAt l a v 1164 q mark := g0.afterReg p1 (by decide)
  have count : HasWord v 5 (BitVec.ofNat 64 payload.length) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_reg e p1 (n := 6) (by decide +kernel)
    (inst1164 v (e.controls _ p1.frame).2.1) (validReg _ (by decide)) 4096
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let w := regStep l.actualEntry 1164 v 6 4096
  change At (a := a) l w 1166 at p2
  have g2 : ScanAt l a w 1166 q mark := g1.afterReg p2 (by decide)
  have top : HasWord w 6 4096 := word_set (validReg _ (by decide)) _
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 6) (dst := 6) (by decide +kernel)
    (inst1166 w (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ top (-16) rfl
  let y := regStep l.actualEntry 1166 w 6 4080
  change At (a := a) l y 1168 at p3
  have g3 : ScanAt l a y 1168 q mark := g2.afterReg p3 (by decide)
  have w6 : HasWord y 6 4080 := word_set (validReg _ (by decide)) _
  have w5 : HasWord y 5 (BitVec.ofNat 64 payload.length) := (count.regKeep (by decide)).regKeep (by decide)
  have w10 : HasWord y 10 cur := ((lo.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have w19 : HasWord y 19 (endOf cur payload) := ((stop.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have cmp := one_bltu e p3 (lhs := 6) (rhs := 5) (target := 1412)
    (by decide +kernel) (inst1168 y (e.controls _ p3.frame).2.2) 244 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) w6 w5 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1156) 1156 s,
      observe (address l.actualEntry 1160) 1160 u,
      observe (address l.actualEntry 1164) 1164 v,
      observe (address l.actualEntry 1166) 1166 w,
      observe (address l.actualEntry 1168) 1168 y] =
      matchSizeLog a.b := by rw [← e.located.entry];rfl
  have path := order.1.path.append (r0.path.append (r1.path.append (r2.path.append cmp.1.path)))
  change Path engine .linuxRV a.b [observe (address l.actualEntry 1156) 1156 s,
      observe (address l.actualEntry 1160) 1160 u,
      observe (address l.actualEntry 1164) 1164 v,
      observe (address l.actualEntry 1166) 1166 w,
      observe (address l.actualEntry 1168) 1168 y] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (matchSizeScope e)
  rw [len,show (4080 : Address).toNat = 4080 by rfl] at cmp run
  by_cases large : 4080 < payload.length
  · simp only [decide_eq_true_eq,if_pos large] at cmp run ⊢
    exact ⟨_,run,⟨g3.jump cmp.2,h.loop.input,w19.jump⟩,h.input,w10.jump,w5.jump⟩
  · simp only [decide_eq_true_eq,if_neg large] at cmp run ⊢
    exact ⟨_,run,⟨g3.skip cmp.2,h.loop.input,w19.skip⟩,h.input,w10.skip,w5.skip⟩

end Sig

namespace Alpn

def matchSizeLog (b : Buffers) : List Event :=
  [⟨address b.entry 1226,fetchWidth (address b.entry 1226) 1226,[]⟩,
   ⟨address b.entry 1230,fetchWidth (address b.entry 1230) 1230,[]⟩,
   ⟨address b.entry 1232,fetchWidth (address b.entry 1232) 1232,[]⟩,
   ⟨address b.entry 1234,fetchWidth (address b.entry 1234) 1234,[]⟩]

theorem matchSizeScope (e : Loaded l a) : Scoped .linuxRV a.b (matchSizeLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1226)
    (by change 1226 + _ ≤ 1482;have := (fw 1226).2;omega) (fw 1226).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1230)
    (by change 1230 + _ ≤ 1482;have := (fw 1230).2;omega) (fw 1230).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1232)
    (by change 1232 + _ ≤ 1482;have := (fw 1232).2;omega) (fw 1232).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1234)
    (by change 1234 + _ ≤ 1482;have := (fw 1234).2;omega) (fw 1234).1 noAccess) ?_
  exact .empty

theorem matchSize (e : Loaded l a) (c : Children RAMMachine)
    (h : PayloadAt l a s 1226 cur payload xs q mark 16) :
    ∃ t, Route engine .linuxRV a.b c ((matchSizeLog a.b).map Observation.step) s t ∧
      SizedAt l a t (if 4080 < payload.length then 1412 else 1238) cur payload xs q mark := by
  have g := h.loop.scan
  have f := g.exit
  have dist : endOf cur payload - cur = BitVec.ofNat 64 payload.length := by
    rw [endOf,BitVec.add_comm,BitVec.add_sub_cancel]
  have len : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
    have := h.bound
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have g0 := g
  have p0 := f.pc
  have lo := h.start
  have stop := h.loop.cursor
  obtain ⟨r0,p1⟩ := one_sub e p0 (lhs := 19) (rhs := 10) (dst := 5)
    (by decide +kernel) (inst1226 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ stop lo rfl
  rw [dist] at r0 p1
  let v := regStep l.actualEntry 1226 s 5 (BitVec.ofNat 64 payload.length)
  change At (a := a) l v 1230 at p1
  have g1 : ScanAt l a v 1230 q mark := g0.afterReg p1 (by decide)
  have count : HasWord v 5 (BitVec.ofNat 64 payload.length) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_reg e p1 (n := 6) (by decide +kernel)
    (inst1230 v (e.controls _ p1.frame).2.1) (validReg _ (by decide)) 4096
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let w := regStep l.actualEntry 1230 v 6 4096
  change At (a := a) l w 1232 at p2
  have g2 : ScanAt l a w 1232 q mark := g1.afterReg p2 (by decide)
  have top : HasWord w 6 4096 := word_set (validReg _ (by decide)) _
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 6) (dst := 6) (by decide +kernel)
    (inst1232 w (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ top (-16) rfl
  let y := regStep l.actualEntry 1232 w 6 4080
  change At (a := a) l y 1234 at p3
  have g3 : ScanAt l a y 1234 q mark := g2.afterReg p3 (by decide)
  have w6 : HasWord y 6 4080 := word_set (validReg _ (by decide)) _
  have w5 : HasWord y 5 (BitVec.ofNat 64 payload.length) := (count.regKeep (by decide)).regKeep (by decide)
  have w10 : HasWord y 10 cur := ((lo.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have w19 : HasWord y 19 (endOf cur payload) := ((stop.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have cmp := one_bltu e p3 (lhs := 6) (rhs := 5) (target := 1412)
    (by decide +kernel) (inst1234 y (e.controls _ p3.frame).2.2) 178 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) w6 w5 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1226) 1226 s,
      observe (address l.actualEntry 1230) 1230 v,
      observe (address l.actualEntry 1232) 1232 w,
      observe (address l.actualEntry 1234) 1234 y] =
      matchSizeLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append (r1.path.append (r2.path.append cmp.1.path))
  change Path engine .linuxRV a.b [observe (address l.actualEntry 1226) 1226 s,
      observe (address l.actualEntry 1230) 1230 v,
      observe (address l.actualEntry 1232) 1232 w,
      observe (address l.actualEntry 1234) 1234 y] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (matchSizeScope e)
  rw [len,show (4080 : Address).toNat = 4080 by rfl] at cmp run
  by_cases large : 4080 < payload.length
  · simp only [decide_eq_true_eq,if_pos large] at cmp run ⊢
    exact ⟨_,run,⟨g3.jump cmp.2,h.loop.input,w19.jump⟩,h.input,w10.jump,w5.jump⟩
  · simp only [decide_eq_true_eq,if_neg large] at cmp run ⊢
    exact ⟨_,run,⟨g3.skip cmp.2,h.loop.input,w19.skip⟩,h.input,w10.skip,w5.skip⟩

end Alpn

end Quic.OnClientHello.RISCV64
