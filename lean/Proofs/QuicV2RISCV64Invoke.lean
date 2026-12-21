import Proofs.QuicVgetRISCV64
import Proofs.QuicV2RISCV64Leaf
import Expected.QuicV2RISCV64Plan

noncomputable section
namespace Quic.V2.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress wireBytes)
open Quic.Put24.Contract (Load)
open Registered (Public)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}


theorem Chain.append {es ds : List TraceEvent} {u : RAMMachine}
    (x : Chain g m es t) (y : Chain g t ds u) : Chain g m (es ++ ds) u := by
  induction x with
  | done => exact y
  | next pc lo hi access step _ ih => exact .next pc lo hi access step (ih y)
  | invoke entry base resume path result ret _ ih =>
    rw [List.append_assoc]
    exact .invoke entry base resume path result ret (ih y)

namespace Leaf
open Quic.Vget.RISCV64 (Entry Context available readByte selectedWidth NormalReturn referenceMemory)
variable {p c target : Address} {w : Nat} {n : Address} {bs : List UInt8}

structure Back (g : Guest) (m t : RAMMachine) (p c target n : Address) (w : Nat) : Prop where
  chain : Chain g m (leafTrace g.key p c n w) t
  pc : t.regs.get? .PC = some target
  present : RetainsRegs m t
  preserve : ∀ r : Register, ¬ ScratchRegister r → t.regs.get? r = m.regs.get? r

theorem Back.safe (b : Back g m t p c target n w) {u : RAMMachine}
    (s : Safe g u) (regs : u.regs = m.regs) (mem : t.mem = u.mem) : Safe g t := by
  have eq : ∀ r, ¬ ScratchRegister r → t.regs.get? r = u.regs.get? r := by
    intro r hr
    rw [regs,b.preserve _ hr]
  refine ⟨⟨fun r hr => (eq r (fun e => hr (.inl e))).trans (s.regs r hr),?_,?_⟩,
    (eq _ (by simp [ScratchRegister])).trans s.sp,?_,?_,?_⟩
  · intro i hi; rw [mem,s.ram i hi]
  · intro i hi;rw [mem];exact s.retains i hi
  · intro i hi
    rw [← s.kept i hi]
    apply wordSame
    intro j hj
    unfold Guest.read
    rw [mem]
  · intro i hi; rw [mem,s.untouched i hi]
  · intro r live
    apply b.present
    rw [← regs];exact s.present r live

structure Success (g : Guest) (m t : RAMMachine) (p c target n : Address) (w v : Nat)
    : Prop extends Back g m t p c target n w where
  safe : Safe g t
  status : t.regs.get? .x10 = some 0
  width : g.word t (slot g 128) = BitVec.ofNat 64 w
  value : g.word t (slot g 136) = BitVec.ofNat 64 v
  cursor : g.word t (slot g 144) = g.word m (slot g 144)

structure Failure (g : Guest) (m t : RAMMachine) (p c target n : Address) (w : Nat)
    : Prop extends Back g m t p c target n w where
  safe : Safe g t
  status : t.regs.get? .x10 = some 2
  memory : t.mem = m.mem

theorem invoke (h : Grants g) (f : Safe g m) (a : Args g m p c target)
    (size : g.word m c = n) (width : Quic.Vget.width n (g.read m) p = w)
    (bytes : wireBytes n (g.read m) p = bs) :
    (fits n w → ∃ t v, Success g m t p c target n w v ∧ Quic.Vget.reference bs = .ok (w,v,bs.drop w)) ∧
    (¬ fits n w → ∃ t, Failure g m t p c target n w ∧ Quic.Vget.reference bs = .error 2) := by
  obtain ⟨mode,entry⟩ := admitCall h f a
  let ctx := context g m p c target mode
  obtain ⟨t,path,mem,ret,_,present⟩ := Quic.Vget.RISCV64.runWithRegisters ctx entry
  have b : Back g m t p c target n w := by
    refine ⟨?_,ret.1,present,?_⟩
    · have ch : Chain g m (Quic.Vget.RISCV64.expectedTrace ctx ++ []) t :=
        .invoke entry rfl a.returnPC path mem ret (.done _)
      rw [List.append_nil] at ch
      change Chain g m (leafTrace g.key p c (g.word m c) (Quic.Vget.width (g.word m c) (g.read m) p)) t at ch
      rwa [size,width] at ch
    · intro r hr
      simp only [ScratchRegister,not_or] at hr
      exact ret.2.2 r hr.1 hr.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1
        hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.2
  have status := ret.2.1
  change t.regs.get? .x10 = some (Quic.Vget.statusWord (g.word m c) (g.read m) p) at status
  unfold Quic.Vget.statusWord at status
  rw [size,bytes] at status
  have eq : relativeAddress (g.phys (slot g 128)) 8 = savePhys g 17 := (h.resultLinear 8 (by decide)).symm
  change t.mem = Quic.Vget.writeReference (g.word m c) (g.read m) p m.mem
    (fun i v => (patchWord (store g m 16 i) (relativeAddress (g.phys (slot g 128)) 8) v).mem) at mem
  unfold Quic.Vget.writeReference at mem
  rw [size,bytes,eq] at mem
  constructor
  · intro good
    obtain ⟨v,ref⟩ := Decode.success (n := n) (f := g.read m) (a := p) (by rw [width]; exact good)
    rw [width,bytes] at ref
    rw [ref] at status mem
    let x := BitVec.ofNat 64 w
    let y := BitVec.ofNat 64 v
    change t.mem = (store g (store g m 16 x) 17 y).mem at mem
    have same (p : Address) : g.word t p = g.word (store g (store g m 16 x) 17 y) p := by
      apply wordSame
      intro i hi
      unfold Guest.read
      rw [mem]
    refine ⟨t,v,⟨b,b.safe ((f.write h (i := 16) (by decide) (by decide) x).write h
      (i := 17) (by decide) (by decide) y) (by simp only [store,wordRegs]) mem,status,?_,?_,?_⟩,ref⟩
    · rw [same,storeOther h (j := 16) (by decide) (by decide) (by decide),storeAt h (by decide)]
    · rw [same,storeAt h (by decide)]
    · rw [same,storeOther h (j := 18) (by decide) (by decide) (by decide),
        storeOther h (j := 18) (by decide) (by decide) (by decide)]
  · intro bad
    have ref := Decode.failure (n := n) (f := g.read m) (a := p) (by rw [width]; exact bad)
    rw [bytes] at ref
    rw [ref] at status mem
    exact ⟨t,⟨b,b.safe f rfl mem,status,mem⟩,ref⟩

end Leaf

end Quic.V2.RISCV64
