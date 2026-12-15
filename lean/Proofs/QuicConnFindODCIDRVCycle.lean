import Proofs.QuicConnFindODCIDRVFlow

noncomputable section
namespace Quic.ConnFindODCID.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

variable {l : Load .linuxRV} {x : Invocation} {e : Entry l x} {s t : RAMMachine} {off : Nat}

set_option maxHeartbeats 9000000

theorem oneSlot {i n : Nat} (ok : Cursor e i (n+1) s) (limit : n+1 < 65536)
    (lt : i < reader.count x.mapping x.buffers) (room : 32 ≤ reader.capacity x.mapping x.buffers) :
    let c := check (reader.query x.mapping x.buffers)
      (reader.slot x.mapping (slotAddress x.buffers ConnAt.tableOffset i))
    ∃ t, Prefix (l.actualCall+4) s (cycleTrace .linuxRV l.actualEntry x.buffers i c) t ∧
      if c = .hit then Publish e (BitVec.ofNat 64 (ConnAt.slotOffset ConnAt.tableOffset i)) t
      else Cursor e (i+1) n t := by
  dsimp only
  rw [checkWords,compareWords]
  obtain ⟨s0,entry,h0,f0⟩ := enterLoop ok limit
  obtain ⟨s1,t0,h1,f1⟩ := test0 h0 f0 lt
  by_cases bad0 : BitVec.ofNat 32 (reader.number x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 4) 4) = 0
  · rw [if_pos bad0] at h1 ⊢
    obtain ⟨t,skip,next⟩ := bump h1 f1
    exact ⟨t,entry.append (t0.append (skip)),next⟩
  rw [if_neg bad0] at h1 ⊢
  obtain ⟨s2,t1,h2,f2⟩ := test1 h1 f1 lt
  by_cases bad1 : reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 16) = 0
  · rw [if_pos bad1] at h2 ⊢
    obtain ⟨t,skip,next⟩ := bump h2 f2
    exact ⟨t,entry.append (t0.append (t1.append (skip))),next⟩
  rw [if_neg bad1] at h2 ⊢
  obtain ⟨s3,t2,h3,f3⟩ := test2 h2 f2 lt
  by_cases bad2 : reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 8) ≠ 1
  · rw [if_pos bad2] at h3 ⊢
    obtain ⟨t,skip,next⟩ := bump h3 f3
    exact ⟨t,entry.append (t0.append (t1.append (t2.append (skip)))),next⟩
  rw [if_neg bad2] at h3 ⊢
  obtain ⟨s4,t3,h4,f4⟩ := test3 h3 f3 lt
  by_cases bad3 : reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 32) ≠ reader.word x.mapping x.buffers.socket
  · rw [if_pos bad3] at h4 ⊢
    obtain ⟨t,skip,next⟩ := bump h4 f4
    exact ⟨t,entry.append (t0.append (t1.append (t2.append (t3.append (skip))))),next⟩
  rw [if_neg bad3] at h4 ⊢
  obtain ⟨s5,t4,h5,f5⟩ := test4 h4 f4 lt
  by_cases bad4 : reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 232) ≠ reader.word x.mapping x.buffers.cid
  · rw [if_pos bad4] at h5 ⊢
    obtain ⟨t,skip,next⟩ := bump h5 f5
    exact ⟨t,entry.append (t0.append (t1.append (t2.append (t3.append (t4.append (skip)))))),next⟩
  rw [if_neg bad4] at h5 ⊢
  obtain ⟨s6,t5,h6,f6⟩ := test5 h5 f5 lt room
  by_cases bad5 : reader.word x.mapping (x.buffers.cid + 8) ≠ reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 240)
  · rw [if_pos bad5] at h6 ⊢
    obtain ⟨t,skip,next⟩ := bump h6 f6
    exact ⟨t,entry.append (t0.append (t1.append (t2.append (t3.append (t4.append (t5.append (skip))))))),next⟩
  rw [if_neg bad5] at h6 ⊢
  obtain ⟨s7,t6,h7,f7⟩ := test6 h6 f6 lt room
  by_cases bad6 : reader.word x.mapping (x.buffers.cid + 16) ≠ reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 248)
  · rw [if_pos bad6] at h7 ⊢
    obtain ⟨t,skip,next⟩ := bump h7 f7
    exact ⟨t,entry.append (t0.append (t1.append (t2.append (t3.append (t4.append (t5.append (t6.append (skip)))))))),next⟩
  rw [if_neg bad6] at h7 ⊢
  obtain ⟨s8,t7,h8,f8⟩ := test7 h7 f7 lt room
  by_cases bad7 : reader.word x.mapping (x.buffers.cid + 24) ≠ reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 256)
  · rw [if_pos bad7] at h8 ⊢
    obtain ⟨t,skip,next⟩ := bump h8 f8
    exact ⟨t,entry.append (t0.append (t1.append (t2.append (t3.append (t4.append (t5.append (t6.append (t7.append (skip))))))))),next⟩
  rw [if_neg bad7] at h8 ⊢
  obtain ⟨s9,t8,h9,f9⟩ := test8 h8 f8 lt
  by_cases bad8 : reader.word x.mapping x.buffers.address ≠ reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 40)
  · rw [if_pos bad8] at h9 ⊢
    obtain ⟨t,skip,next⟩ := bump h9 f9
    exact ⟨t,entry.append (t0.append (t1.append (t2.append (t3.append (t4.append (t5.append (t6.append (t7.append (t8.append (skip)))))))))),next⟩
  rw [if_neg bad8] at h9 ⊢
  obtain ⟨s10,t9,h10,f10⟩ := test9 h9 f9 lt
  by_cases bad9 : reader.word x.mapping (x.buffers.address + 8) ≠ reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 48)
  · rw [if_pos bad9] at h10 ⊢
    obtain ⟨t,skip,next⟩ := bump h10 f10
    exact ⟨t,entry.append (t0.append (t1.append (t2.append (t3.append (t4.append (t5.append (t6.append (t7.append (t8.append (t9.append (skip))))))))))),next⟩
  rw [if_neg bad9] at h10 ⊢
  obtain ⟨s11,t10,h11,f11⟩ := test10 h10 f10 lt
  by_cases bad10 : reader.word x.mapping (x.buffers.address + 16) ≠ reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 56)
  · rw [if_pos bad10] at h11 ⊢
    obtain ⟨t,skip,next⟩ := bump h11 f11
    exact ⟨t,entry.append (t0.append (t1.append (t2.append (t3.append (t4.append (t5.append (t6.append (t7.append (t8.append (t9.append (t10.append (skip)))))))))))),next⟩
  rw [if_neg bad10] at h11 ⊢
  obtain ⟨s12,t11,h12,f12⟩ := test11 h11 f11 lt
  by_cases bad11 : reader.word x.mapping (x.buffers.address + 24) ≠ reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 64)
  · rw [if_pos bad11] at h12 ⊢
    obtain ⟨t,skip,next⟩ := bump h12 f12
    exact ⟨t,entry.append (t0.append (t1.append (t2.append (t3.append (t4.append (t5.append (t6.append (t7.append (t8.append (t9.append (t10.append (t11.append (skip))))))))))))),next⟩
  rw [if_neg bad11] at h12 ⊢
  obtain ⟨t,hit,out⟩ := foundSlot h12 f12
  exact ⟨t,entry.append (t0.append (t1.append (t2.append (t3.append (t4.append (t5.append (t6.append (t7.append (t8.append (t9.append (t10.append (t11.append (hit))))))))))))),out⟩


def scan (e : Entry l x) (room : 32 ≤ reader.capacity x.mapping x.buffers) :
    Scan .linuxRV l.actualEntry reader x.mapping x.buffers RAMMachine where
  run := Prefix (l.actualCall+4)
  append := Prefix.append
  ready i n s := Cursor e i n s ∧ i+n = reader.count x.mapping x.buffers
  publish := Publish e
  empty := fun _ _ ok => exitEmpty ok.1
  step := by
    intro i n s lt ok
    have limit := e.layout.count
    obtain ⟨cur,count⟩ := ok
    obtain ⟨t,run,next⟩ := oneSlot cur (by omega) lt room
    refine ⟨t,run,?_⟩
    split at next <;> rename_i eq
    · rw [if_pos eq]; exact next
    · rw [if_neg eq]; exact ⟨next,by omega⟩

end Quic.ConnFindODCID.RISCV64
