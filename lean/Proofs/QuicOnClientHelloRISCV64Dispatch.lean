import Proofs.QuicOnClientHelloRISCV64TagCases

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
variable {q : Offers} {mark cur : Address} {payload xs : Wire} {tag : Nat}

def skipTagLog (b : Buffers) : List Event :=
  [⟨address b.entry 636,fetchWidth (address b.entry 636) 636,[]⟩]

theorem skipTagScope (e : Loaded l a) : Scoped .linuxRV a.b (skipTagLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 636)
    (by change 636 + _ ≤ 1482;have := (fw 636).2;omega) (fw 636).1 noAccess) ?_
  exact .empty

theorem skipTag (e : Loaded l a) (c : Children RAMMachine)
    (h : PayloadAt l a s 636 cur payload xs q mark tag) :
    ∃ t, Route engine .linuxRV a.b c ((skipTagLog a.b).map Observation.step) s t ∧
      PayloadAt l a t 458 cur payload xs q mark tag := by
  have g := h.loop.scan
  have f := g.exit
  obtain ⟨r,p1⟩ := one_jal e f.pc (dest := 458) (by decide +kernel)
    (inst636 s (e.controls _ f.pc.frame).2.1) (-178) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have path := r.path
  change Path engine .linuxRV a.b [_] s _ at path
  have events : [observe (address l.actualEntry 636) 636 s] = skipTagLog a.b := by
    rw [← e.located.entry];rfl
  rw [events] at path
  exact ⟨_,.block path (skipTagScope e),h.jump p1⟩

def handlerOffset (tag : Nat) : Nat :=
  if tag = 43 then 638 else
  if tag = 10 then 760 else
  if tag = 51 then 906 else
  if tag = 13 then 1156 else
  if tag = 16 then 1226 else
  if tag = 57 then 1292 else
  458

def dispatchLog (b : Buffers) (tag : Nat) : List Event :=
  loadTagLog b ++
    tag43Log b ++ (if tag = 43 then [] else
    tag10Log b ++ (if tag = 10 then [] else
    tag51Log b ++ (if tag = 51 then [] else
    tag13Log b ++ (if tag = 13 then [] else
    tag16Log b ++ (if tag = 16 then [] else
    tag57Log b ++ (if tag = 57 then [] else
    skipTagLog b))))))

theorem dispatchCost (b : Buffers) (tag : Nat) :
    (dispatchLog b tag).length ≤ 14 := by
  unfold dispatchLog
  repeat' split
  all_goals exact Nat.le_of_ble_eq_true rfl

theorem dispatch (e : Loaded l a) (c : Children RAMMachine)
    (h : PayloadAt l a s 592 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine .linuxRV a.b c ((dispatchLog a.b tag).map Observation.step) s t ∧
      PayloadAt l a t (handlerOffset tag) cur payload xs q mark tag := by
  obtain ⟨s0,r0,h0⟩ := loadTag e c h
  obtain ⟨s1,r1,h1⟩ := tag43 e c h0 bound
  by_cases test1 : tag = 43
  · rw [if_pos test1] at h1
    refine ⟨s1,?_,?_⟩
    · simp only [dispatchLog,if_pos test1,List.append_nil,List.map_append]
      exact (r0.append r1)
    · simp only [handlerOffset,if_pos test1]
      exact h1.data
  rw [if_neg test1] at h1
  obtain ⟨s2,r2,h2⟩ := tag10 e c h1 bound
  by_cases test2 : tag = 10
  · rw [if_pos test2] at h2
    refine ⟨s2,?_,?_⟩
    · simp only [dispatchLog,if_neg test1,if_pos test2,List.append_nil,List.map_append]
      exact ((r0.append r1).append r2)
    · simp only [handlerOffset,if_neg test1,if_pos test2]
      exact h2.data
  rw [if_neg test2] at h2
  obtain ⟨s3,r3,h3⟩ := tag51 e c h2 bound
  by_cases test3 : tag = 51
  · rw [if_pos test3] at h3
    refine ⟨s3,?_,?_⟩
    · simp only [dispatchLog,if_neg test1,if_neg test2,if_pos test3,List.append_nil,List.map_append]
      exact (((r0.append r1).append r2).append r3)
    · simp only [handlerOffset,if_neg test1,if_neg test2,if_pos test3]
      exact h3.data
  rw [if_neg test3] at h3
  obtain ⟨s4,r4,h4⟩ := tag13 e c h3 bound
  by_cases test4 : tag = 13
  · rw [if_pos test4] at h4
    refine ⟨s4,?_,?_⟩
    · simp only [dispatchLog,if_neg test1,if_neg test2,if_neg test3,if_pos test4,List.append_nil,List.map_append]
      exact ((((r0.append r1).append r2).append r3).append r4)
    · simp only [handlerOffset,if_neg test1,if_neg test2,if_neg test3,if_pos test4]
      exact h4.data
  rw [if_neg test4] at h4
  obtain ⟨s5,r5,h5⟩ := tag16 e c h4 bound
  by_cases test5 : tag = 16
  · rw [if_pos test5] at h5
    refine ⟨s5,?_,?_⟩
    · simp only [dispatchLog,if_neg test1,if_neg test2,if_neg test3,if_neg test4,if_pos test5,List.append_nil,List.map_append]
      exact (((((r0.append r1).append r2).append r3).append r4).append r5)
    · simp only [handlerOffset,if_neg test1,if_neg test2,if_neg test3,if_neg test4,if_pos test5]
      exact h5.data
  rw [if_neg test5] at h5
  obtain ⟨s6,r6,h6⟩ := tag57 e c h5 bound
  by_cases test6 : tag = 57
  · rw [if_pos test6] at h6
    refine ⟨s6,?_,?_⟩
    · simp only [dispatchLog,if_neg test1,if_neg test2,if_neg test3,if_neg test4,if_neg test5,if_pos test6,List.append_nil,List.map_append]
      exact ((((((r0.append r1).append r2).append r3).append r4).append r5).append r6)
    · simp only [handlerOffset,if_neg test1,if_neg test2,if_neg test3,if_neg test4,if_neg test5,if_pos test6]
      exact h6.data
  rw [if_neg test6] at h6
  obtain ⟨t,back,loop⟩ := skipTag e c h6.data
  refine ⟨t,?_,?_⟩
  · simp only [dispatchLog,if_neg test1,if_neg test2,if_neg test3,if_neg test4,if_neg test5,if_neg test6,List.map_append]
    exact ((((((r0.append r1).append r2).append r3).append r4).append r5).append r6).append back
  · simp only [handlerOffset,if_neg test1,if_neg test2,if_neg test3,if_neg test4,if_neg test5,if_neg test6]
    exact loop

end Quic.OnClientHello.RISCV64
