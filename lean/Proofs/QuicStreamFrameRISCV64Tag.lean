import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64Writing

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {fit : representable a.b.q}

theorem writeTag (e : Loaded l a) (res : CheckedReader l a fit s 0) (reach : reachesReader a.b.q fit) :
    ∃ t, Path engine .linuxRV a.b (tagLog a.b) s t ∧
      Writing l a fit t 254 [tag a.b.q fit] := by
  have g := e.geometry
  have h : ExitAt l a s 236 := res.exitAt
  have fill := res.beginHeader reach
  have vals := fill.requestWords g e.fields (fun _ valid => mappedWord valid rfl)
  have arg := g.requestRead (d := 56) (by decide)
  have read : canRead a.b (a.b.request+56) 8 :=
    ⟨by decide,g.requestAligned (d := 56) (by decide) (by decide),.inr (.inr (.inl arg))⟩
  have start : mappedBytes (mapping a s) (a.b.request+56) 8 = startWord a.b.q :=
    (mappedWord (subvalid g.args arg) rfl).trans vals.start
  obtain ⟨r0,p1⟩ := one_load8 e h.pc (src := 20) (dst := 6) (by decide +kernel)
    (inst236 s (e.controls _ h.pc.frame).2.2) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ res.request 56 rfl (a.b.request+56) rfl read (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [start] at r0 p1
  let s1 := regStep l.actualEntry 236 s 6 (startWord a.b.q)
  change At (a := a) l s1 240 s at p1
  have out : HasWord s1 19 a.b.output := res.output.regKeep (by decide)
  have low : HasWord s1 6 (startWord a.b.q) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 19) (rhs := 6) (dst := 19) (by decide +kernel)
    (inst240 s1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ _ out low rfl
  let s2 := regStep l.actualEntry 240 s1 19 a.b.cursor
  change At (a := a) l s2 242 s at p2
  have sp1 : HasWord s1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have sp2 : HasWord s2 2 (a.b.fp .linuxRV) := sp1.regKeep (by decide)
  have dest : HasWord s2 19 a.b.cursor := word_set (validReg _ (by decide)) _
  have stack := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have permit : canRead a.b (localPtr .linuxRV a.b 56) 8 :=
    ⟨by decide,g.localAlign (off := 56) (by decide) (by decide),.inr (.inr (.inr (.inr stack)))⟩
  obtain ⟨r2,p3⟩ := one_load8 e p2 (src := 2) (dst := 6) (by decide +kernel)
    (inst242 s2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ sp2 168 rfl (localPtr .linuxRV a.b 56) rfl permit (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  let f := finWord (plan a.b.q fit).fin
  have fin : mappedBytes (mapping a s2) (localPtr .linuxRV a.b 56) 8 = f :=
    (mappedWord (subvalid g.stack stack) rfl).trans
      (fill.get g (by simp [f,stagedReader,sizeSlots,lengthSlots]))
  rw [fin] at r2 p3
  let s3 := regStep l.actualEntry 242 s2 6 f
  change At (a := a) l s3 244 s at p3
  have flag : HasWord s3 6 f := word_set (validReg _ (by decide)) _
  obtain ⟨r3,p4⟩ := one_ori e p3 (src := 6) (dst := 5) (by decide +kernel)
    (inst244 s3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ flag 14 rfl
  let value := f ||| 14
  let s4 := regStep l.actualEntry 244 s3 5 value
  change At (a := a) l s4 248 s at p4
  have val : HasWord s4 5 value := word_set (validReg _ (by decide)) _
  have d3 : HasWord s3 19 a.b.cursor := dest.regKeep (by decide)
  have d4 : HasWord s4 19 a.b.cursor := d3.regKeep (by decide)
  have write : canWrite a.b a.b.cursor 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inr (.inl (cursorSlot g reach))⟩
  obtain ⟨r4,p5⟩ := one_store1 e p4 (base := 19) (src := 5) (by decide +kernel)
    (inst248 s4 (e.controls _ p4.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ _ d4 val 0 rfl (BitVec.add_zero _) write write.2.1
  let s5 := storeStep l.actualEntry 248 s4 (a.physical a.b.cursor) 1 (value.setWidth 8)
  change At (a := a) l s5 252 s at p5
  have d5 : HasWord s5 19 a.b.cursor := d4.storeKeep
  obtain ⟨r5,p6⟩ := one_addi e p5 (src := 19) (dst := 19) (by decide +kernel)
    (inst252 s5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ d5 1 rfl
  let t := regStep l.actualEntry 252 s5 19 (a.b.cursor+1)
  change At (a := a) l t 254 s at p6
  have wrote : ByteWrite (bytes a s) (bytes a t) a.b.cursor (tag a.b.q fit) := by
    have v : UInt8.ofBitVec (value.setWidth 8) = tag a.b.q fit := by
      unfold value f tag
      cases (plan a.b.q fit).fin <;> rfl
    rw [← v]
    exact byteWrite e (stage l.actualEntry 248 s4) write _
  have filled := fill.append g (ys := [tag a.b.q fit]) (by
    change 1 ≤ overhead _ _;have := (overheadBound a.b.q fit).1;omega)
    (by simpa [StreamRead.address] using wrote.single)
  have path0 := r0.path
  have path2 := r2.path
  have path4 := r4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 236,fetchWidth (address l.actualEntry 236) 236,
    [(.read,reg s .x20+56,8)]⟩] s s1 at path0
  change Path engine .linuxRV a.b [⟨address l.actualEntry 242,fetchWidth (address l.actualEntry 242) 242,
    [(.read,reg s2 .x2+168,8)]⟩] s2 s3 at path2
  change Path engine .linuxRV a.b [⟨address l.actualEntry 248,fetchWidth (address l.actualEntry 248) 248,
    [(.write,reg s4 .x19,1)]⟩] s4 s5 at path4
  have req : reg s .x20 = a.b.request := by
    have q : s.regs.get? .x20 = some a.b.request := res.request
    simp [reg,q]
  have ptr : reg s4 .x19 = a.b.cursor := by
    have q : s4.regs.get? .x19 = some a.b.cursor := d4
    simp [reg,q]
  rw [req] at path0
  rw [reg2 sp2] at path2
  rw [ptr] at path4
  have keep {i : Nat} {v : Address} (prev : HasWord s i v) (ok : xreg i ≠ xreg 19)
      (not5 : xreg i ≠ xreg 5) (not6 : xreg i ≠ xreg 6) : HasWord t i v := by
    have k1 : HasWord s1 i v := prev.regKeep not6
    have k2 : HasWord s2 i v := k1.regKeep ok
    have k3 : HasWord s3 i v := k2.regKeep not6
    have k4 : HasWord s4 i v := k3.regKeep not5
    have k5 : HasWord s5 i v := k4.storeKeep
    exact k5.regKeep ok
  have flag4 : HasWord s4 6 f := flag.regKeep (by decide)
  have flag5 : HasWord s5 6 f := flag4.storeKeep
  have finalFlag : HasWord t 6 f := flag5.regKeep (by decide)
  rw [tagLog,e.located.entry]
  refine ⟨t,path0.append (r1.path.append (path2.append (r3.path.append (path4.append r5.path)))),
    ⟨p6.reset,keep h.sp (by decide) (by decide) (by decide),filled.restore g⟩,filled,
    word_set (validReg _ (by decide)) _,
    keep res.stream (by decide) (by decide) (by decide),
    keep res.request (by decide) (by decide) (by decide),
    keep res.packet (by decide) (by decide) (by decide),
    keep res.report (by decide) (by decide) (by decide),
    keep res.count (by decide) (by decide) (by decide),
    keep res.total (by decide) (by decide) (by decide),finalFlag⟩

end Quic.StreamFrame.RISCV64
