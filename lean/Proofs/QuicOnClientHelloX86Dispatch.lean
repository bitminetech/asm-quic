import Proofs.QuicOnClientHelloX86TagCases

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {payload xs : Wire} {tag : Nat}

def skipTagLog (b : Buffers) : List Event :=
  [⟨b.entry+1136,5,[]⟩]

theorem skipTagScope (e : Loaded l a) : Scoped os.profile a.b (skipTagLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1136)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem skipTag (e : Loaded l a) (c : Children Cpu)
    (h : PayloadAt a s 1136 cur payload xs q mark tag) :
    ∃ t, Route engine os.profile a.b c ((skipTagLog a.b).map Observation.step) s t ∧
      PayloadAt a t 823 cur payload xs q mark tag := by
  have g := h.loop.scan
  have f := g.exit
  have p0 : s.rip = a.b.entry + 1136 := f.pc
  have r := at_inst1136 e f.frame f.live p0
  have path : Path engine os.profile a.b (skipTagLog a.b) s (inst1136 s) := by
    simpa [observe,skipTagLog,p0] using r
  have run := Route.block (c := c) path (skipTagScope e)
  have target : s.rip+5+(-318) = a.b.entry + 823 := by
    rw [p0];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+823) = true :=
    (e.executable _ (e.geometry.site (d := 823) (by rw [size os];decide))).2
  rw [inst1136,target,Cpu.setRipChecked,if_pos canon] at run
  exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
    g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,
    h.loop.input,h.loop.cursor⟩,h.input,h.start,h.last,h.size,h.key,h.bound⟩

def handlerOffset (tag : Nat) : Nat :=
  if tag = 43 then 1141 else
  if tag = 10 then 1381 else
  if tag = 51 then 1659 else
  if tag = 13 then 2111 else
  if tag = 16 then 2202 else
  if tag = 57 then 2282 else
  823

def dispatchLog (p : Profile) (b : Buffers) (tag : Nat) : List Event :=
  loadTagLog p b ++
    tag43Log b ++ (if tag = 43 then [] else
    tag10Log b ++ (if tag = 10 then [] else
    tag51Log b ++ (if tag = 51 then [] else
    tag13Log b ++ (if tag = 13 then [] else
    tag16Log b ++ (if tag = 16 then [] else
    tag57Log b ++ (if tag = 57 then [] else
    skipTagLog b))))))

theorem dispatchCost (p : Profile) (b : Buffers) (tag : Nat) :
    (dispatchLog p b tag).length ≤ 14 := by
  unfold dispatchLog
  repeat' split
  all_goals exact Nat.le_of_ble_eq_true rfl

theorem dispatch (e : Loaded l a) (c : Children Cpu)
    (h : PayloadAt a s 1075 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine os.profile a.b c ((dispatchLog os.profile a.b tag).map Observation.step) s t ∧
      PayloadAt a t (handlerOffset tag) cur payload xs q mark tag := by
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

end Quic.OnClientHello.X86_64
