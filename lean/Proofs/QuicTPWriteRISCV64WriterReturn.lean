import Proofs.QuicTPWriteRISCV64WriterGrant
import Proofs.QuicTPIntRISCV64WriterCall

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64
variable {i : Fin 3} {x dst : Address}

structure WriterReturn (a : Invocation) (i : Fin 3) (t : RAMMachine) : Prop where
  frame : PlatformFrame a t
  pc : t.regs.get? .PC = some (writerResultPC (a.b.child .integer) i 0)
  sp : t.regs.get? .x2 = some (frameBase a.b)

theorem Environment.encodeFree (z : Environment a) (e : Loaded l a) (j : Nat) (hj : j < 16) :
    ¬ a.footprint (a.physical (temp a.b 160) + BitVec.ofNat 64 j).toNat := by
  by_cases first : j < 8
  · exact (e.localSlot (j := 160) (by decide) (by decide)).free e _ first
  rw [← z.contiguous j hj]
  have loc := (e.inFrame (j := 160) (n := 16) (by decide) (by decide)).1
  have p := Quic.HeapAlloc.Registered.inside_offset (Quic.StreamFree.Registered.subvalid e.geometry.scratch loc)
    (d := j) (w := 1) (by change j+1 ≤ 16;omega) (by decide)
  have w : canWrite a.b (temp a.b 160+BitVec.ofNat 64 j) 1 :=
    ⟨by decide,Nat.mod_one _,.inr (.inr (Quic.StreamFree.Registered.subinside loc p))⟩
  simpa using e.writesApart _ _ w 0 (by decide)

theorem encodedLimit (x : Address) (valid : x.toNat < 2^62) :
    (Vput.encode (UInt64.ofBitVec x) valid).length ≤ 8 := by
  rw [Vput.encode_loopBytes,Vput.loopBytes_length]
  change Vput.widthClass x ≤ 8
  unfold Vput.widthClass
  split <;> try decide
  split <;> try decide
  split <;> decide

theorem resultPC (b : Address) (i : Fin 3) :
    callResume b (writerCallIndex i) = writerResultPC b i 0 := by
  have offsets : ∀ j : Fin 3, callOffset (writerCallIndex j) + 4 = writerResultOffset j 0 := by
    decide +kernel
  unfold callResume callPC writerResultPC linkedAddress
  rw [BitVec.add_assoc,show (4 : Address) = BitVec.ofNat 64 4 from rfl,← BitVec.ofNat_add,offsets]

theorem StageStart.writerReturn (h : StageStart a i s x dst) (e : Loaded l a) (z : Environment a)
    (bound : x.toNat < 2^62) {st mode} (g : WriterGrant (bridging a s i x dst)
      (a.b.child .integer) i (operands a x dst) (writerContext a i (writerStart a s i x dst) st mode))
    {trace} (ran : Vput.RISCV64.final (writerContext a i (writerStart a s i x dst) st mode) =
      .ok (some trace) t) : WriterReturn a i t := by
  let c := writerContext a i (writerStart a s i x dst) st mode
  have setup := h.writerEntry e z
  have placed := admitWriter _ _ _ _ c g setup bound
  have f := (h.frame.bridge (a.b.child .integer) i (operands a x dst)).writingFrame e i x dst 7
  obtain ⟨pce,te,enabled,land,staged,m,fetch⟩ := f.nestedFetch e z (writerCallIndex i)
  obtain ⟨u,es,_,_,leaf,_,_,_,_,_,_,pc,_,header,payload,kept,_⟩ :=
    writer_call_equal _ _ _ _ m setup pce te enabled land staged fetch c placed
  change Vput.RISCV64.final c = _ at ran
  rw [ran] at leaf
  cases leaf
  rw [resultPC] at pc
  have prior : PlatformFrame a c.initial := h.writerFrame e
  have regs := (Vput.RISCV64.equal.callingConvention c placed.entry t trace ran).2
  refine ⟨⟨?_,?_,?_⟩,pc,(regs .x2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans placed.entry.stackReg⟩
  · intro r hr
    refine (prior.regs r hr).trans (regs r ?_ ?_ ?_ ?_ ?_ ?_).symm
    all_goals intro eq; subst r; exact hr (by simp [platformReg,volatileReg,ScratchRegister])
  · intro j hj
    refine (prior.ram j hj).trans (kept j ?_).symm
    intro n hn eq
    change n < 8 + (Vput.encode (UInt64.ofBitVec x) bound).length at hn
    have := encodedLimit x bound
    exact z.encodeFree e n (by omega) (eq ▸ hj)
  · intro j hj
    by_cases hit : ∃ n < 8 + (Vput.encode (UInt64.ofBitVec x) bound).length,
        j = (c.physical + BitVec.ofNat 64 n).toNat
    · obtain ⟨n,hn,rfl⟩ := hit
      by_cases first : n < 8
      · rw [header n first];rfl
      · have pos : n-8 < (Vput.encode (UInt64.ofBitVec x) bound).length := by omega
        have eq : c.physical + BitVec.ofNat 64 n = Vput.wireAddress c.physical (n-8) := by
          rw [Vput.wireAddress,Nat.add_sub_of_le (by omega : 8 ≤ n)]
        rw [eq,payload _ pos]
        rfl
    · rw [kept j (fun n hn eq => hit ⟨n,hn,eq⟩)]
      exact prior.retains j hj

end Quic.TPWrite.RISCV64
