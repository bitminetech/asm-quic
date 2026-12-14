import Proofs.QuicConnFindODCIDARM64Flow

namespace Quic.ConnFindODCID.ARM64

open Arm64 Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

variable {base target : Word} {m : Memory} {s : State} {b : Buffers} {i n : Nat}

variable {u : State}


set_option maxHeartbeats 9000000

theorem oneSlot (os : OS) (ok : Cursor base target u b i (n+1) s)
    (grant : Access u.mem b i) (limit : n+1 < 65536) :
    let c := check (reader.query u.mem b) (reader.slot u.mem (slotAddress b ConnAt.tableOffset i))
    ∃ t, Prefix (program base) target s (cycleTrace os.profile base b i c) t ∧
      if c = .hit then Publish base target u b (BitVec.ofNat 64 (ConnAt.slotOffset ConnAt.tableOffset i)) t
      else Cursor base target u b (i+1) n t := by
  dsimp only
  rw [classify_eq,classify]
  obtain ⟨s0,entry,h0,f0⟩ := enterLoop ok limit
  obtain ⟨s1,t0,h1,f1⟩ := test0 h0 f0 grant
  by_cases bad0 : u.mem.read32 (slotAddress b ConnAt.tableOffset i + 4) = 0
  · rw [if_pos bad0] at h1 ⊢
    obtain ⟨t,skip,next⟩ := bump h1 f1
    refine ⟨t,?_,next⟩
    have run := entry.append (t0.append (skip))
    cases os <;> exact run
  rw [if_neg bad0] at h1 ⊢
  obtain ⟨s2,t1,h2,f2⟩ := test1 h1 f1 grant
  by_cases bad1 : u.mem.read64 (slotAddress b ConnAt.tableOffset i + 16) = 0
  · rw [if_pos bad1] at h2 ⊢
    obtain ⟨t,skip,next⟩ := bump h2 f2
    refine ⟨t,?_,next⟩
    have run := entry.append (t0.append (t1.append (skip)))
    cases os <;> exact run
  rw [if_neg bad1] at h2 ⊢
  obtain ⟨s3,t2,h3,f3⟩ := test2 h2 f2 grant
  by_cases bad2 : u.mem.read64 (slotAddress b ConnAt.tableOffset i + 8) ≠ 1
  · rw [if_pos bad2] at h3 ⊢
    obtain ⟨t,skip,next⟩ := bump h3 f3
    refine ⟨t,?_,next⟩
    have run := entry.append (t0.append (t1.append (t2.append (skip))))
    cases os <;> exact run
  rw [if_neg bad2] at h3 ⊢
  obtain ⟨s4,t3,h4,f4⟩ := test3 h3 f3 grant
  by_cases bad3 : u.mem.read64 (slotAddress b ConnAt.tableOffset i + 32) ≠ u.mem.read64 b.socket
  · rw [if_pos bad3] at h4 ⊢
    obtain ⟨t,skip,next⟩ := bump h4 f4
    refine ⟨t,?_,next⟩
    have run := entry.append (t0.append (t1.append (t2.append (t3.append (skip)))))
    cases os <;> exact run
  rw [if_neg bad3] at h4 ⊢
  obtain ⟨s5,t4,h5,f5⟩ := test4 h4 f4 grant
  by_cases bad4 : u.mem.read64 (slotAddress b ConnAt.tableOffset i + 232) ≠ u.mem.read64 b.cid
  · rw [if_pos bad4] at h5 ⊢
    obtain ⟨t,skip,next⟩ := bump h5 f5
    refine ⟨t,?_,next⟩
    have run := entry.append (t0.append (t1.append (t2.append (t3.append (t4.append (skip))))))
    cases os <;> exact run
  rw [if_neg bad4] at h5 ⊢
  obtain ⟨s6,t5,h6,f6⟩ := test5 h5 f5 grant
  by_cases bad5 : u.mem.read64 (b.cid + 8) ≠ u.mem.read64 (slotAddress b ConnAt.tableOffset i + 240)
  · rw [if_pos bad5] at h6 ⊢
    obtain ⟨t,skip,next⟩ := bump h6 f6
    refine ⟨t,?_,next⟩
    have run := entry.append (t0.append (t1.append (t2.append (t3.append (t4.append (t5.append (skip)))))))
    cases os <;> exact run
  rw [if_neg bad5] at h6 ⊢
  obtain ⟨s7,t6,h7,f7⟩ := test6 h6 f6 grant
  by_cases bad6 : u.mem.read64 (b.cid + 16) ≠ u.mem.read64 (slotAddress b ConnAt.tableOffset i + 248)
  · rw [if_pos bad6] at h7 ⊢
    obtain ⟨t,skip,next⟩ := bump h7 f7
    refine ⟨t,?_,next⟩
    have run := entry.append (t0.append (t1.append (t2.append (t3.append (t4.append (t5.append (t6.append (skip))))))))
    cases os <;> exact run
  rw [if_neg bad6] at h7 ⊢
  obtain ⟨s8,t7,h8,f8⟩ := test7 h7 f7 grant
  by_cases bad7 : u.mem.read64 (b.cid + 24) ≠ u.mem.read64 (slotAddress b ConnAt.tableOffset i + 256)
  · rw [if_pos bad7] at h8 ⊢
    obtain ⟨t,skip,next⟩ := bump h8 f8
    refine ⟨t,?_,next⟩
    have run := entry.append (t0.append (t1.append (t2.append (t3.append (t4.append (t5.append (t6.append (t7.append (skip)))))))))
    cases os <;> exact run
  rw [if_neg bad7] at h8 ⊢
  obtain ⟨s9,t8,h9,f9⟩ := test8 h8 f8 grant
  by_cases bad8 : u.mem.read64 b.address ≠ u.mem.read64 (slotAddress b ConnAt.tableOffset i + 40)
  · rw [if_pos bad8] at h9 ⊢
    obtain ⟨t,skip,next⟩ := bump h9 f9
    refine ⟨t,?_,next⟩
    have run := entry.append (t0.append (t1.append (t2.append (t3.append (t4.append (t5.append (t6.append (t7.append (t8.append (skip))))))))))
    cases os <;> exact run
  rw [if_neg bad8] at h9 ⊢
  obtain ⟨s10,t9,h10,f10⟩ := test9 h9 f9 grant
  by_cases bad9 : u.mem.read64 (b.address + 8) ≠ u.mem.read64 (slotAddress b ConnAt.tableOffset i + 48)
  · rw [if_pos bad9] at h10 ⊢
    obtain ⟨t,skip,next⟩ := bump h10 f10
    refine ⟨t,?_,next⟩
    have run := entry.append (t0.append (t1.append (t2.append (t3.append (t4.append (t5.append (t6.append (t7.append (t8.append (t9.append (skip)))))))))))
    cases os <;> exact run
  rw [if_neg bad9] at h10 ⊢
  obtain ⟨s11,t10,h11,f11⟩ := test10 h10 f10 grant
  by_cases bad10 : u.mem.read64 (b.address + 16) ≠ u.mem.read64 (slotAddress b ConnAt.tableOffset i + 56)
  · rw [if_pos bad10] at h11 ⊢
    obtain ⟨t,skip,next⟩ := bump h11 f11
    refine ⟨t,?_,next⟩
    have run := entry.append (t0.append (t1.append (t2.append (t3.append (t4.append (t5.append (t6.append (t7.append (t8.append (t9.append (t10.append (skip))))))))))))
    cases os <;> exact run
  rw [if_neg bad10] at h11 ⊢
  obtain ⟨s12,t11,h12,f12⟩ := test11 h11 f11 grant
  by_cases bad11 : u.mem.read64 (b.address + 24) ≠ u.mem.read64 (slotAddress b ConnAt.tableOffset i + 64)
  · rw [if_pos bad11] at h12 ⊢
    obtain ⟨t,skip,next⟩ := bump h12 f12
    refine ⟨t,?_,next⟩
    have run := entry.append (t0.append (t1.append (t2.append (t3.append (t4.append (t5.append (t6.append (t7.append (t8.append (t9.append (t10.append (t11.append (skip)))))))))))))
    cases os <;> exact run
  rw [if_neg bad11] at h12 ⊢
  obtain ⟨t,last,pub⟩ := foundSlot h12 f12
  refine ⟨t,?_,pub⟩
  have run := entry.append (t0.append (t1.append (t2.append (t3.append (t4.append (t5.append (t6.append (t7.append (t8.append (t9.append (t10.append (t11.append (last)))))))))))))
  cases os <;> exact run

def scan {os : OS} {l : Load os.profile} {x : Invocation} (e : Entry os l x)
    (room : 32 ≤ reader.capacity x.cpu.mem (buffers x.cpu)) :
    Scan os.profile l.actualEntry reader x.cpu.mem (buffers x.cpu) State where
  run := Prefix (program l.actualEntry) (l.actualCall+4)
  append := Prefix.append
  ready i n s := Cursor l.actualEntry (l.actualCall+4) x.cpu (buffers x.cpu) i n s ∧
    i+n = reader.count x.cpu.mem (buffers x.cpu)
  publish := Publish l.actualEntry (l.actualCall+4) x.cpu (buffers x.cpu)
  empty := fun _ _ ok => exitEmpty os ok.1
  step := by
    intro i n s bound ok
    have limit := e.layout.count
    obtain ⟨cur,count⟩ := ok
    obtain ⟨t,run,next⟩ := oneSlot os cur (accessAt e room bound) (by omega)
    refine ⟨t,run,?_⟩
    split at next <;> rename_i eq
    · rw [if_pos eq]; exact next
    · rw [if_neg eq]; exact ⟨next,by omega⟩


end Quic.ConnFindODCID.ARM64
