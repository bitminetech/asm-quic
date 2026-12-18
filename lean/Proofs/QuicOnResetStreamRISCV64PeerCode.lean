import Proofs.QuicOnResetStreamRISCV64Active


noncomputable section
namespace Quic.OnResetStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def peerCodeLog (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 90, 4, [(.read,p.request+16,8)]⟩,
   ⟨p.entry + 94, 4, [(.write,loc,8)]⟩]

theorem peerCode (e : Loaded load a) (k : Active a s 90) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (peerCodeLog a.b (location a.input 56)) s t ∧
      Active a t 98 ∧ bytes a t = withCode a.input (bytes a s) := by
  have g := e.geometry
  have c := k.base
  have pc := k.pc
  have f := field a.input g nz 56 (by decide) (by decide)
  have inReq := Framed.requestSame e c.frame
  have read := codeRead a.input g inReq
  have fit := subvalid g.event g.maximum.1
  have p33 := c.atPC e pc
  have r33 := one_load8 e p33 (by decide) (src := 19) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ k.inputAddr 16 rfl (a.b.request+16) rfl
    ⟨.inr (.inr rfl),g.maximum.2.2,.inl g.maximum.1⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r33
  rw [mappedWord (a := a) (s := s) fit rfl,read] at r33
  let u34 := regStep load.actualEntry 90 s 5 (codeWord a.input)
  have p34 : At (a := a) load u34 94 := r33.2
  have v34 : HasWord u34 5 (codeWord a.input) := word_set (validReg _ (by decide)) _
  have adr33 : reg s .x19 = a.b.request := by
    have hw : s.regs.get? .x19 = some (a.b.request) := k.inputAddr
    simp [reg,hw]
  have adr34 : reg u34 .x20 = pointer a.input := by
    have hw : u34.regs.get? .x20 = some (pointer a.input) := (k.ptr.regKeep (by decide))
    simp [reg,hw]
  have allowed : canWrite a.b (location a.input 56) 8 := ⟨.inr (.inr rfl),f.aligned,.inr (.inl f.scope)⟩
  have step := one_store8 e p34 (by decide) (base := 20) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (codeWord a.input) _ (k.ptr.regKeep (by decide)) v34 56 rfl rfl allowed f.aligned
  let t := storeStep load.actualEntry 94 u34 (a.physical (location a.input 56)) 8
    ((codeWord a.input).setWidth (8*8))
  have pt : At (a := a) load t 98 := step.2
  have mem : bytes a t = written (bytes a s) (location a.input 56) (codeWord a.input) :=
    store_bytes (s := u34) e f.fit allowed (codeWord a.input)
  have frame := c.frame.word pt.frame allowed mem
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes a t) := by
    rw [mem]
    intro i hi
    exact (arena_preserves f.scope (g.stateApart (by simp)) (save_cell e i hi).read _ _).trans
      (c.spill i hi)
  refine ⟨t,?_,⟨⟨frame,fun _ _ => rfl,spill,(c.sp.regKeep (by decide)).storeKeep⟩,?_,
    (k.state.regKeep (by decide)).storeKeep,
    (k.output.regKeep (by decide)).storeKeep,
    (k.inputAddr.regKeep (by decide)).storeKeep,
    (k.ptr.regKeep (by decide)).storeKeep,
    (k.owner.regKeep (by decide)).storeKeep⟩,mem⟩
  · have run := r33.1.append step.1
    simp only [observe,e.width,List.cons_append,List.nil_append,adr33,adr34] at run
    unfold peerCodeLog
    rw [e.entry]
    exact run
  · rw [e.entry]
    exact pt.pc

end Quic.OnResetStream.RISCV64
