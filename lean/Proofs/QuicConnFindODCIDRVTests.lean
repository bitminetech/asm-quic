import Proofs.QuicConnFindODCIDRVSteps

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

variable {i n : Nat}

structure Safe (x : Invocation) (s : RAMMachine) : Prop where
  mem : s.mem = x.cpu.mem
  output : s.regs.get? .x15 = some x.buffers.output

structure Inv (x : Invocation) (i n : Nat) (s : RAMMachine) extends Safe x s where
  cid : s.regs.get? .x10 = some x.buffers.cid
  socket : s.regs.get? .x11 = some (reader.word x.mapping x.buffers.socket)
  address : s.regs.get? .x12 = some x.buffers.address
  node : s.regs.get? .x13 = some x.buffers.node
  length : s.regs.get? .x14 = some (reader.word x.mapping x.buffers.cid)
  count : s.regs.get? .x16 = some (BitVec.ofNat 64 n)
  slot : s.regs.get? .x17 = some (slotAddress x.buffers ConnAt.tableOffset i)
  stride : s.regs.get? .x7 = some 2520

def Cursor {l : Load .linuxRV} {x : Invocation} (e : Entry l x) (i n : Nat) (s : RAMMachine) :=
  Ready e 48 s ∧ Inv x i n s

def Publish {l : Load .linuxRV} {x : Invocation} (e : Entry l x) (v : Word) (s : RAMMachine) :=
  Ready e 212 s ∧ Safe x s ∧ s.regs.get? .x17 = some v

theorem grantQuery (e : Entry l x) (room : 32 ≤ reader.capacity x.mapping x.buffers)
    (j : Nat) (mul : j % 8 = 0) (within : j+8 ≤ 32) :
    Grant e (x.buffers.cid + BitVec.ofNat 64 j) 8 :=
  grant e ⟨x.buffers.cid,x.extents.cid⟩ (by simp [Buffers.inputRegions]) _ _ (by decide)
    mul (Nat.le_trans within (Nat.le_trans room e.layout.capacity))

theorem grantAddress (e : Entry l x) (j : Nat) (mul : j % 8 = 0) (within : j+8 ≤ 32) :
    Grant e (x.buffers.address + BitVec.ofNat 64 j) 8 :=
  grant e ⟨x.buffers.address,32⟩ (by simp [Buffers.inputRegions]) _ _ (by decide) mul within


theorem Inv.keep (f : Inv x i n s) (same : Same s t) : Inv x i n t :=
  ⟨⟨same.1.symm.trans f.mem,same.reg (by decide) (by decide) f.output⟩,
    same.reg (by decide) (by decide) f.cid,
    same.reg (by decide) (by decide) f.socket,
    same.reg (by decide) (by decide) f.address,
    same.reg (by decide) (by decide) f.node,
    same.reg (by decide) (by decide) f.length,
    same.reg (by decide) (by decide) f.count,
    same.reg (by decide) (by decide) f.slot,
    same.reg (by decide) (by decide) f.stride⟩

theorem Inv.temp5 (f : Inv x i n s) (l : Load .linuxRV) (off : Nat) (v : Word) :
    Inv x i n (advance l s off .x5 v) := by
  refine ⟨⟨f.mem,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp (config := {decide := true}) only [advance,stage,read_put,read_put_other, f.output, f.cid, f.socket, f.address, f.node, f.length, f.count, f.slot, f.stride]

theorem Inv.temp6 (f : Inv x i n s) (l : Load .linuxRV) (off : Nat) (v : Word) :
    Inv x i n (advance l s off .x6 v) := by
  refine ⟨⟨f.mem,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp (config := {decide := true}) only [advance,stage,read_put,read_put_other, f.output, f.cid, f.socket, f.address, f.node, f.length, f.count, f.slot, f.stride]

theorem test0 (h : Ready e 52 s) (f : Inv x i n s)
    (lt : i < reader.count x.mapping x.buffers) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(52,4), (56,4)]
      [⟨.read,(slotAddress x.buffers ConnAt.tableOffset i) + 4,4⟩]) t ∧ Ready e (if BitVec.ofNat 32 (reader.number x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 4) 4) = 0 then 188 else 60) t ∧ Inv x i n t := by
  obtain ⟨p,hp⟩ := step52 h f.slot (grantSlot e lt 4 4 (by decide) (by decide) (by decide))
  obtain ⟨t,branch,next,same⟩ := edge56 hp
    (a := (BitVec.ofNat 32 (reader.number x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 4) 4)).zeroExtend 64) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other])
  have eq (w : BitVec 32) : w.zeroExtend 64 = 0 ↔ w = 0 := by
    change w.setWidth 64 = 0 ↔ w = 0
    constructor
    · intro h
      apply BitVec.eq_of_toNat_eq
      have ht := congrArg BitVec.toNat h
      simp [BitVec.toNat_setWidth] at ht ⊢
      omega
    · intro h
      rw [h]; rfl
  simp only [eq] at next
  refine ⟨t,p.append branch,next,?_⟩
  exact Inv.keep (f.temp5 _ _ _) same

theorem test1 (h : Ready e 60 s) (f : Inv x i n s)
    (lt : i < reader.count x.mapping x.buffers) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(60,4), (64,4)]
      [⟨.read,(slotAddress x.buffers ConnAt.tableOffset i) + 16,8⟩]) t ∧ Ready e (if reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 16) = 0 then 188 else 68) t ∧ Inv x i n t := by
  obtain ⟨p,hp⟩ := step60 h f.slot (grantSlot e lt 16 8 (by decide) (by decide) (by decide))
  obtain ⟨t,branch,next,same⟩ := edge64 hp
    (a := reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 16)) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other])
  refine ⟨t,p.append branch,next,?_⟩
  exact Inv.keep (f.temp5 _ _ _) same

theorem test2 (h : Ready e 68 s) (f : Inv x i n s)
    (lt : i < reader.count x.mapping x.buffers) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(68,4), (72,4), (76,4)]
      [⟨.read,(slotAddress x.buffers ConnAt.tableOffset i) + 8,8⟩]) t ∧ Ready e (if reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 8) ≠ 1 then 188 else 80) t ∧ Inv x i n t := by
  obtain ⟨p,hp⟩ := step68 h f.slot (grantSlot e lt 8 8 (by decide) (by decide) (by decide))
  obtain ⟨q,hq⟩ := step72 hp
  obtain ⟨t,branch,next,same⟩ := edge76 hq
    (a := reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 8)) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]) (b := 1) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other])
  refine ⟨t,p.append (q.append branch),next,?_⟩
  exact Inv.keep ((f.temp5 _ _ _).temp6 _ _ _) same

theorem test3 (h : Ready e 80 s) (f : Inv x i n s)
    (lt : i < reader.count x.mapping x.buffers) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(80,4), (84,4)]
      [⟨.read,(slotAddress x.buffers ConnAt.tableOffset i) + 32,8⟩]) t ∧ Ready e (if reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 32) ≠ reader.word x.mapping x.buffers.socket then 188 else 88) t ∧ Inv x i n t := by
  obtain ⟨p,hp⟩ := step80 h f.slot (grantSlot e lt 32 8 (by decide) (by decide) (by decide))
  obtain ⟨t,branch,next,same⟩ := edge84 hp
    (a := reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 32)) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]) (b := reader.word x.mapping x.buffers.socket) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]; exact f.socket)
  refine ⟨t,p.append branch,next,?_⟩
  exact Inv.keep (f.temp5 _ _ _) same

theorem test4 (h : Ready e 88 s) (f : Inv x i n s)
    (lt : i < reader.count x.mapping x.buffers) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(88,4), (92,4)]
      [⟨.read,(slotAddress x.buffers ConnAt.tableOffset i) + 232,8⟩]) t ∧ Ready e (if reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 232) ≠ reader.word x.mapping x.buffers.cid then 188 else 96) t ∧ Inv x i n t := by
  obtain ⟨p,hp⟩ := step88 h f.slot (grantSlot e lt 232 8 (by decide) (by decide) (by decide))
  obtain ⟨t,branch,next,same⟩ := edge92 hp
    (a := reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 232)) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]) (b := reader.word x.mapping x.buffers.cid) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]; exact f.length)
  refine ⟨t,p.append branch,next,?_⟩
  exact Inv.keep (f.temp5 _ _ _) same

theorem test5 (h : Ready e 96 s) (f : Inv x i n s)
    (lt : i < reader.count x.mapping x.buffers) (room : 32 ≤ reader.capacity x.mapping x.buffers) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(96,4), (100,4), (104,4)]
      [⟨.read,(x.buffers.cid + 8),8⟩,⟨.read,(slotAddress x.buffers ConnAt.tableOffset i) + 240,8⟩]) t ∧ Ready e (if reader.word x.mapping (x.buffers.cid + 8) ≠ reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 240) then 188 else 108) t ∧ Inv x i n t := by
  have read := grantQuery e room 8 (by decide) (by decide)
  obtain ⟨p,hp⟩ := step96 h f.cid read
  obtain ⟨q,hq⟩ := step100 hp (a := slotAddress x.buffers ConnAt.tableOffset i) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]; exact f.slot) (grantSlot e lt 240 8 (by decide) (by decide) (by decide))
  obtain ⟨t,branch,next,same⟩ := edge104 hq
    (a := reader.word x.mapping (x.buffers.cid + 8)) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]) (b := reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 240)) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other])
  refine ⟨t,p.append (q.append branch),next,?_⟩
  exact Inv.keep ((f.temp5 _ _ _).temp6 _ _ _) same

theorem test6 (h : Ready e 108 s) (f : Inv x i n s)
    (lt : i < reader.count x.mapping x.buffers) (room : 32 ≤ reader.capacity x.mapping x.buffers) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(108,4), (112,4), (116,4)]
      [⟨.read,(x.buffers.cid + 16),8⟩,⟨.read,(slotAddress x.buffers ConnAt.tableOffset i) + 248,8⟩]) t ∧ Ready e (if reader.word x.mapping (x.buffers.cid + 16) ≠ reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 248) then 188 else 120) t ∧ Inv x i n t := by
  have read := grantQuery e room 16 (by decide) (by decide)
  obtain ⟨p,hp⟩ := step108 h f.cid read
  obtain ⟨q,hq⟩ := step112 hp (a := slotAddress x.buffers ConnAt.tableOffset i) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]; exact f.slot) (grantSlot e lt 248 8 (by decide) (by decide) (by decide))
  obtain ⟨t,branch,next,same⟩ := edge116 hq
    (a := reader.word x.mapping (x.buffers.cid + 16)) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]) (b := reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 248)) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other])
  refine ⟨t,p.append (q.append branch),next,?_⟩
  exact Inv.keep ((f.temp5 _ _ _).temp6 _ _ _) same

theorem test7 (h : Ready e 120 s) (f : Inv x i n s)
    (lt : i < reader.count x.mapping x.buffers) (room : 32 ≤ reader.capacity x.mapping x.buffers) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(120,4), (124,4), (128,4)]
      [⟨.read,(x.buffers.cid + 24),8⟩,⟨.read,(slotAddress x.buffers ConnAt.tableOffset i) + 256,8⟩]) t ∧ Ready e (if reader.word x.mapping (x.buffers.cid + 24) ≠ reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 256) then 188 else 132) t ∧ Inv x i n t := by
  have read := grantQuery e room 24 (by decide) (by decide)
  obtain ⟨p,hp⟩ := step120 h f.cid read
  obtain ⟨q,hq⟩ := step124 hp (a := slotAddress x.buffers ConnAt.tableOffset i) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]; exact f.slot) (grantSlot e lt 256 8 (by decide) (by decide) (by decide))
  obtain ⟨t,branch,next,same⟩ := edge128 hq
    (a := reader.word x.mapping (x.buffers.cid + 24)) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]) (b := reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 256)) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other])
  refine ⟨t,p.append (q.append branch),next,?_⟩
  exact Inv.keep ((f.temp5 _ _ _).temp6 _ _ _) same

theorem test8 (h : Ready e 132 s) (f : Inv x i n s)
    (lt : i < reader.count x.mapping x.buffers) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(132,4), (136,4), (140,4)]
      [⟨.read,x.buffers.address,8⟩,⟨.read,(slotAddress x.buffers ConnAt.tableOffset i) + 40,8⟩]) t ∧ Ready e (if reader.word x.mapping x.buffers.address ≠ reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 40) then 188 else 144) t ∧ Inv x i n t := by
  have read := grantAddress e 0 (by decide) (by decide)
  simp only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] at read
  obtain ⟨p,hp⟩ := step132 h f.address read
  obtain ⟨q,hq⟩ := step136 hp (a := slotAddress x.buffers ConnAt.tableOffset i) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]; exact f.slot) (grantSlot e lt 40 8 (by decide) (by decide) (by decide))
  obtain ⟨t,branch,next,same⟩ := edge140 hq
    (a := reader.word x.mapping x.buffers.address) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]) (b := reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 40)) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other])
  refine ⟨t,p.append (q.append branch),next,?_⟩
  exact Inv.keep ((f.temp5 _ _ _).temp6 _ _ _) same

theorem test9 (h : Ready e 144 s) (f : Inv x i n s)
    (lt : i < reader.count x.mapping x.buffers) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(144,4), (148,4), (152,4)]
      [⟨.read,(x.buffers.address + 8),8⟩,⟨.read,(slotAddress x.buffers ConnAt.tableOffset i) + 48,8⟩]) t ∧ Ready e (if reader.word x.mapping (x.buffers.address + 8) ≠ reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 48) then 188 else 156) t ∧ Inv x i n t := by
  have read := grantAddress e 8 (by decide) (by decide)
  obtain ⟨p,hp⟩ := step144 h f.address read
  obtain ⟨q,hq⟩ := step148 hp (a := slotAddress x.buffers ConnAt.tableOffset i) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]; exact f.slot) (grantSlot e lt 48 8 (by decide) (by decide) (by decide))
  obtain ⟨t,branch,next,same⟩ := edge152 hq
    (a := reader.word x.mapping (x.buffers.address + 8)) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]) (b := reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 48)) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other])
  refine ⟨t,p.append (q.append branch),next,?_⟩
  exact Inv.keep ((f.temp5 _ _ _).temp6 _ _ _) same

theorem test10 (h : Ready e 156 s) (f : Inv x i n s)
    (lt : i < reader.count x.mapping x.buffers) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(156,4), (160,4), (164,4)]
      [⟨.read,(x.buffers.address + 16),8⟩,⟨.read,(slotAddress x.buffers ConnAt.tableOffset i) + 56,8⟩]) t ∧ Ready e (if reader.word x.mapping (x.buffers.address + 16) ≠ reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 56) then 188 else 168) t ∧ Inv x i n t := by
  have read := grantAddress e 16 (by decide) (by decide)
  obtain ⟨p,hp⟩ := step156 h f.address read
  obtain ⟨q,hq⟩ := step160 hp (a := slotAddress x.buffers ConnAt.tableOffset i) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]; exact f.slot) (grantSlot e lt 56 8 (by decide) (by decide) (by decide))
  obtain ⟨t,branch,next,same⟩ := edge164 hq
    (a := reader.word x.mapping (x.buffers.address + 16)) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]) (b := reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 56)) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other])
  refine ⟨t,p.append (q.append branch),next,?_⟩
  exact Inv.keep ((f.temp5 _ _ _).temp6 _ _ _) same

theorem test11 (h : Ready e 168 s) (f : Inv x i n s)
    (lt : i < reader.count x.mapping x.buffers) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(168,4), (172,4), (176,4)]
      [⟨.read,(x.buffers.address + 24),8⟩,⟨.read,(slotAddress x.buffers ConnAt.tableOffset i) + 64,8⟩]) t ∧ Ready e (if reader.word x.mapping (x.buffers.address + 24) ≠ reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 64) then 188 else 180) t ∧ Inv x i n t := by
  have read := grantAddress e 24 (by decide) (by decide)
  obtain ⟨p,hp⟩ := step168 h f.address read
  obtain ⟨q,hq⟩ := step172 hp (a := slotAddress x.buffers ConnAt.tableOffset i) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]; exact f.slot) (grantSlot e lt 64 8 (by decide) (by decide) (by decide))
  obtain ⟨t,branch,next,same⟩ := edge176 hq
    (a := reader.word x.mapping (x.buffers.address + 24)) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]) (b := reader.word x.mapping (slotAddress x.buffers ConnAt.tableOffset i + 64)) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other])
  refine ⟨t,p.append (q.append branch),next,?_⟩
  exact Inv.keep ((f.temp5 _ _ _).temp6 _ _ _) same


end Quic.ConnFindODCID.RISCV64
