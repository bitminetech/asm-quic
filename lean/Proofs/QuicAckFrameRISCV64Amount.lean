import Proofs.QuicAckFrameRISCV64Time

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

open Quic.Put24.Contract (Profile)
variable {bs : List UInt8} {r : Interval}
def amountLog (b : Buffers) : List Event :=
  [⟨b.entry + 274,fetchWidth (address b.entry 274) 274,[]⟩]

theorem amountStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p107 : At (a := a) l s 274) (q : Accum a x 0 (selected x).length bs s) :
    ∃ t, Runs a (amountLog a.b) s t ∧ Ready l a 2 (countField h.valid) (x.start+bs.length) t ∧
      Accum a x 0 (selected x).length bs t := by
  obtain ⟨r107,p108⟩ := one_add e p107 (by decide) (lhs := 0) (rhs := 21) (dst := 11)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 _ rfl q.cursor.left rfl
  rw [show (0 : Address) + (BitVec.ofNat 64 (selected x).length) = BitVec.ofNat 64 (selected x).length from BitVec.zero_add _] at r107 p108
  let u108 := regStep l.actualEntry 274 s 11 (BitVec.ofNat 64 (selected x).length)
  change At (a := a) l u108 276 at p108
  have w107 : HasWord u108 11 (BitVec.ofNat 64 (selected x).length) := word_set (validReg _ (by decide)) _
  have m108 : bytes a u108 = bytes a s := moveMem a s _ _ _ _
  have f108 : Steady s u108 := (Steady.refl s).move (by simp [ScratchRegister,xreg])

  rw [amountLog,e.located.entry]
  have c := q.steady f108 m108 (q.next.regKeep (by decide))
  refine ⟨u108,r107,⟨p108,?_,c.next⟩,c⟩
  rw [countNumber];exact w107

theorem amountScope (e : Loaded l a) : Scoped .linuxRV a.b (amountLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  unfold amountLog
  refine Scoped.cons (g.observed (d := 274) (w := (fetchWidth (address a.b.entry 274) 274)) (by rw [len];have := (fw 274).2; omega) (fw 274).1 noAccess) ?_
  exact Scoped.empty

noncomputable def amountFieldLog (b : Buffers) {x : Input} (hv : Valid x) (off : Nat) :
    List (Observation CallLog) :=
  (amountLog b).map Observation.step ++ emitLog b 2 (countField hv) off

theorem amountField (e : Loaded l a) (z : Environment a) (h : Inputs a.b (original a) x)
    (p : At (a := a) l s 274) (q : Accum a x 0 (selected x).length bs s)
    (fit : x.start + (bs ++ Varint.encodeList (countField h.valid)).length ≤ 1184) :
    ∃ t, Route engine .linuxRV a.b (children a z) (amountFieldLog a.b h.valid (x.start+bs.length)) s t ∧
      At (a := a) l t 348 ∧ Accum a x 0 (selected x).length (bs ++ Varint.encodeList (countField h.valid)) t := by
  obtain ⟨u,r,b,c⟩ := amountStep e h p q
  obtain ⟨t,d,pos,acc,_⟩ := advance e z c.cursor c.pkt b fit
  exact ⟨t,Route.append (Route.block r.path (amountScope e)) d,pos,acc⟩

end Quic.AckFrame.RISCV64
