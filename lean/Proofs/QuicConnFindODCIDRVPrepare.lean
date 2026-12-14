import Proofs.QuicConnFindODCIDRVCycle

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

structure Inputs (x : Invocation) (s : RAMMachine) extends Safe x s where
  cid : s.regs.get? .x10 = some x.buffers.cid
  socket : s.regs.get? .x11 = some x.buffers.socket
  address : s.regs.get? .x12 = some x.buffers.address
  node : s.regs.get? .x13 = some x.buffers.node

theorem capacity (e : Entry l x) :
    ∃ t, Prefix (l.actualCall+4) x.cpu
      (emit l.actualEntry [(0,4),(4,4),(8,4)] [⟨.read,x.buffers.capacity,8⟩]) t ∧
      Ready e (if reader.capacity x.mapping x.buffers < 32 then 200 else 12) t ∧ Inputs x t := by
  have h : Ready e 0 x.cpu := ⟨frame_refl _ _,by simpa [site] using e.pc⟩
  have g := grant e ⟨x.buffers.capacity,8⟩ (by simp [Buffers.inputRegions]) 0 8
    (by decide) (by decide) (by simp)
  simp at g
  obtain ⟨a,ha⟩ := step0 h e.capacity g
  obtain ⟨b,hb⟩ := step4 ha
  obtain ⟨t,c,hc,same⟩ := edge8 hb (a := reader.word x.mapping x.buffers.capacity) (b := 32)
    (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other])
  rw [sizeWord] at hc
  refine ⟨t,a.append (b.append c),hc,⟨⟨same.1.symm,?_⟩,?_,?_,?_,?_⟩⟩ <;>
    apply same.reg (by decide) (by decide) <;>
    simp (config := {decide := true}) only [advance,stage,read_put_other,e.output,e.cid,e.socket,e.address,e.node]

theorem checkSize (h : Ready e 12 s) (f : Inputs x s) (room : 32 ≤ reader.capacity x.mapping x.buffers) :
    ∃ t, Prefix (l.actualCall+4) s
      (emit l.actualEntry [(12,4),(16,4),(20,4)] [⟨.read,x.buffers.cid,8⟩]) t ∧
      Ready e (if 20 < (reader.cid x.mapping x.buffers.cid).size then 208 else 24) t ∧
      Inputs x t ∧ t.regs.get? .x14 = some (reader.word x.mapping x.buffers.cid) := by
  have g := grantQuery e room 0 (by decide) (by decide)
  simp at g
  obtain ⟨a,ha⟩ := step12 h f.cid g
  obtain ⟨b,hb⟩ := step16 ha
  obtain ⟨t,c,hc,same⟩ := edge20 hb (a := 20) (b := reader.word x.mapping x.buffers.cid)
    (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other])
  rw [sizeWord] at hc
  refine ⟨t,a.append (b.append c),hc,⟨⟨same.1.symm.trans f.mem,?_⟩,?_,?_,?_,?_⟩,?_⟩ <;>
    apply same.reg (by decide) (by decide) <;>
    simp (config := {decide := true}) only [advance,stage,read_put_other,read_put,f.output,f.cid,f.socket,f.address,f.node]

theorem readTable (h : Ready e 24 s) (f : Inputs x s)
    (len : s.regs.get? .x14 = some (reader.word x.mapping x.buffers.cid)) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(24,4),(28,4),(32,4),(36,4),(40,4),(44,4)]
      [⟨.read,x.buffers.node+920,8⟩,⟨.read,x.buffers.node+912,8⟩,⟨.read,x.buffers.socket,8⟩]) t ∧
      Cursor e 0 (reader.count x.mapping x.buffers) t := by
  have fit := e.layout.tableFits
  rw [e.layout.table] at fit
  unfold ConnAt.slotOffset ConnAt.tableOffset at fit
  have node (j : Nat) (mul : j % 8 = 0) (bound : j ≤ 920) :
      Grant e (x.buffers.node + BitVec.ofNat 64 j) 8 :=
    grant e ⟨x.buffers.node,x.extents.node⟩ (by simp [Buffers.inputRegions]) j 8 (by decide)
      mul (by dsimp; omega)
  have sock := grant e ⟨x.buffers.socket,8⟩ (by simp [Buffers.inputRegions]) 0 8
    (by decide) (by decide) (by simp)
  simp at sock
  obtain ⟨a,ha⟩ := step24 h f.node (node 920 (by decide) (by decide))
  obtain ⟨b,hb⟩ := step28 ha (a := x.buffers.node) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]; exact f.node)
    (node 912 (by decide) (by decide))
  obtain ⟨c,hc⟩ := step32 hb (a := x.buffers.node)
    (b := reader.word x.mapping (x.buffers.node+912)) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]; exact f.node) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other])
  obtain ⟨d,hd⟩ := step36 hc (a := x.buffers.socket) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other]; exact f.socket) sock
  obtain ⟨p,hp⟩ := step40 hd
  obtain ⟨q,hq⟩ := step44 hp (a := 4096) (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other])
  have table : reader.word x.mapping (x.buffers.node+912) = BitVec.ofNat 64 ConnAt.tableOffset :=
    congrArg (BitVec.ofNat 64) e.layout.table
  refine ⟨_,a.append (b.append (c.append (d.append (p.append q)))),hq,
    ⟨⟨f.mem,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩ <;>
    simp (config := {decide := true}) only [advance,stage,read_put,read_put_other,table,
      f.output,f.cid,f.address,f.node,len] <;> rfl

end Quic.ConnFindODCID.RISCV64
