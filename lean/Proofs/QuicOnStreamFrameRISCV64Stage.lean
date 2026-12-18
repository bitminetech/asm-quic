import Proofs.QuicOnStreamFrameRISCV64LimitSetup

noncomputable section
namespace Quic.OnStreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem spillApart (e : Loaded load a) (j : Nat) (hj : j < (saved a).length) :
    let loc := saveBase (buffers a) + BitVec.ofNat 64 (8*j)
    loc.toNat+8 ≤ (a.b.args .linuxRV).toNat ∨ (a.b.args .linuxRV).toNat+32 ≤ loc.toNat := by
  dsimp only
  rw [save_position]
  have g := e.geometry
  have pos := g.fp_nat
  have room := g.below
  unfold writable at room
  change j < 13 at hj
  have size : Registered.frame .linuxRV = 144 := by rfl
  have ptr : a.b.args .linuxRV = a.b.fp .linuxRV + 112 := by rfl
  rw [ptr]
  simp only [buffers,BitVec.toNat_add,BitVec.toNat_ofNat,show (112 : Address).toNat = 112 by rfl]
  omega

theorem requestFin (e : Loaded load a) (f : Framed a s) :
    wordAt (bytes a s) (a.b.request + 40) = BitVec.ofNat 64 a.input.size.fin := by
  have val := (Framed.requestSame e f).read e.geometry 40 (by decide)
  rw [← a.input.final]
  exact val

def stageLog (p : Buffers) : List Event :=
  [⟨p.entry + 90, 4, [(.read, p.request + 40, 8)]⟩,
   ⟨p.entry + 94, 2, [(.write, p.limitArgs .linuxRV, 8)]⟩,
   ⟨p.entry + 96, 4, [(.write, p.limitArgs .linuxRV + 8, 8)]⟩]

theorem stagePair (e : Loaded load a) (k : Guarded a s 90) :
    ∃ t, Runs a (stageLog a.b) s t ∧ Guarded a t 98 ∧
      View a.b (bytes a t) (bytes a s) ∧
      wordAt (bytes a t) (a.b.output+8) = wordAt (bytes a s) (a.b.output+8) ∧
      Staged a.input .linuxRV (bytes a t) := by
  have g := e.geometry
  have c := k.base
  have req := requestCell g 40 (by decide) (by decide)
  obtain ⟨l,r,next⟩ := limitLocals g
  have pos : frameBase (buffers a) + 112 = a.b.limitArgs .linuxRV := by
    rw [limitPos,argPos]
    rfl
  have p32 := c.atPC e k.pc
  have v : mappedBytes (mapping a s) (a.b.request + 40) 8 = BitVec.ofNat 64 a.input.size.fin :=
    (mappedWord req.fit (show bytes a s = _ from rfl)).trans (requestFin e c.frame)
  obtain ⟨r32,p33⟩ := one_load8 e p32 (by decide) (src := 18) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ k.inputAddr 40 rfl _
    (show a.b.request+sign_extend (m := 64) (40#12) = a.b.request+40 from rfl)
    ⟨by decide,req.align,.inl req.hit⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [v] at r32 p33
  let u33 := regStep load.actualEntry 90 s 5 (BitVec.ofNat 64 a.input.size.fin)
  change At (a := a) load u33 94 at p33
  have lo : canWrite a.b (a.b.limitArgs .linuxRV) 8 := ⟨by decide,l.cell.aligned,.inr (.inr l.cell.write)⟩
  have hi : canWrite a.b (a.b.limitArgs .linuxRV+8) 8 := ⟨by decide,r.cell.aligned,.inr (.inr r.cell.write)⟩
  have sp : HasWord u33 2 (frameBase (buffers a)) := c.sp.regKeep (by decide)
  obtain ⟨r33,p34⟩ := one_store8 e p33 (by decide) (base := 2) (src := 22)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ sp
    (k.stop.regKeep (by decide)) 112 rfl pos lo l.cell.aligned
  let u34 := storeStep load.actualEntry 94 u33 (a.physical (a.b.limitArgs .linuxRV)) 8 (stop a.input)
  change At (a := a) load u34 96 at p34
  have fin : HasWord u34 5 (BitVec.ofNat 64 a.input.size.fin) :=
    (word_set (n := 5) (validReg _ (by decide)) _).storeKeep
  have second : frameBase (buffers a) + 120 = a.b.limitArgs .linuxRV + 8 := by
    rw [← pos,BitVec.add_assoc]; rfl
  obtain ⟨r34,p35⟩ := one_store8 e p34 (by decide) (base := 2) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ sp.storeKeep fin
    120 rfl second hi r.cell.aligned
  let u35 := storeStep load.actualEntry 96 u34 (a.physical (a.b.limitArgs .linuxRV+8)) 8
    (BitVec.ofNat 64 a.input.size.fin)
  change At (a := a) load u35 98 at p35
  obtain ⟨f,m⟩ := store_at e (s := u33) (c.frame.mem p33.frame rfl) p34.frame lo (off := 94)
    (w := stop a.input) rfl
  obtain ⟨frame,n⟩ := store_at e f p35.frame hi (off := 96) (w := BitVec.ofNat 64 a.input.size.fin) rfl
  have eq : bytes a u35 = stageWords .linuxRV a.input (bytes a s) := by rw [n,m]; rfl
  have log := r32.append (r33.append r34)
  have reqAddr : reg s .x18 = a.b.request := reg18 k.inputAddr
  have one := reg2 sp
  have two : reg u34 .x2 = frameBase (buffers a) := reg2 sp.storeKeep
  have trace : Runs a (stageLog a.b) s u35 := by
    simp only [observe,e.width,reqAddr,one,two,pos,second,List.nil_append,List.cons_append] at log
    unfold stageLog
    rw [e.located.entry]
    exact log
  refine ⟨u35,trace,⟨⟨frame,fun _ _ => rfl,?_,sp.storeKeep.storeKeep⟩,?_,
    (k.status.regKeep (by decide)).storeKeep.storeKeep,
    (k.state.regKeep (by decide)).storeKeep.storeKeep,
    (k.output.regKeep (by decide)).storeKeep.storeKeep,
    (k.inputAddr.regKeep (by decide)).storeKeep.storeKeep,
    (k.payload.regKeep (by decide)).storeKeep.storeKeep,
    (k.offset.regKeep (by decide)).storeKeep.storeKeep,
    (k.stop.regKeep (by decide)).storeKeep.storeKeep,
    (k.slot.regKeep (by decide)).storeKeep.storeKeep,
    (k.ptr.regKeep (by decide)).storeKeep.storeKeep⟩,?_,?_,?_⟩
  · rw [eq,stageWords]
    exact r.spill (spillApart e) (l.spill (spillApart e) c.spill _) _
  · rw [e.entry]; exact p35.pc
  · rw [eq,stageWords]
    exact (c.view.stack g l.cell.read _).stack g r.cell.read _
  · rw [eq,stageWords,stackKeeps g r.cell.read,stackKeeps g l.cell.read]
  · rw [eq]; exact staged g _ _

end Quic.OnStreamFrame.RISCV64
