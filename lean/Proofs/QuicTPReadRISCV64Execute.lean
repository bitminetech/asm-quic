import Proofs.QuicTPReadRISCV64Certify

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {origin : RAMMachine} {k : ReadKind}

open Quic.RISCV64.WordRAM

theorem Arrived.log (h : Arrived a k origin s cur last wire) (d : DecoderConfig) :
    Quic.Vget.RISCV64.expectedTrace (decoderContext a k s d) = varintLog a.b wire := by
  have size : Quic.Vget.RISCV64.available (decoderContext a k s d) = count wire := h.size
  have data : Stores (Quic.Vget.RISCV64.readByte (decoderContext a k s d))
      (decoderContext a k s d).input (window wire) := h.data
  have width := scratch_width data (size ▸ count_eq wire : (Quic.Vget.RISCV64.available (decoderContext a k s d)).toNat = (window wire).length)
  rw [Quic.Vget.RISCV64.expectedTrace,Quic.Vget.RISCV64.selectedWidth,width,size]
  rfl

theorem Arrived.execute (h : Arrived a k origin s cur last wire) (e : Loaded l a)
    (z : DecoderGrant a) (rest : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      [.nested .varint (.inl (varintLog a.b wire))] s t ∧
      (varintLog a.b wire).length ≤ 67 ∧
      t.regs.get? .PC = some (resume k a.b) ∧ ∃ d, Quic.Vget.RISCV64.NormalReturn (decoderContext a k s d) t ∧
      t.mem = Quic.Vget.RISCV64.referenceMemory (decoderContext a k s d) := by
  obtain ⟨d,cert⟩ := h.certify e z
  have entry := cert.core
  obtain ⟨t,fetch,mem,ret,bound,_⟩ := Decoder.run entry
  rw [h.log d] at fetch bound
  have run : Quic.Vget.RISCV64.Fetched (a.b.child .varint) s (varintLog a.b wire) t := fetch
  have done : t.regs.get? .PC = some (resume k a.b) := ret.1
  have before := beforeReturn e k wire
  have jump : decoderReturn a s t := by
    exact ⟨_,h.returning,_,run,before,done⟩
  have unique : ∀ u, decoderReturn a s u → t = u := by
    rintro u ⟨dest,ra,log,steps,away,exit⟩
    have eq := Option.some.inj (ra.symm.trans h.returning)
    subst dest
    exact firstUnique run steps before away done exit
  have witness : decoderWitness a s t (varintLog a.b wire) := by
    have kind : (callSite (decoderSite k)).kind = .varint := by cases k <;> rfl
    exact ⟨decoderSite k,kind,decoderContext a k s d,rfl,rfl,rfl,rfl,cert,(h.log d).symm,fetch,ret,mem,bound⟩
  exact ⟨t,.call .varint decoderPresent h.pc jump witness unique,Nat.le_trans bound (by decide),done,d,ret,mem⟩

theorem Arrived.result (h : Arrived a k origin s cur last wire) {d : DecoderConfig}

    (ret : Quic.Vget.RISCV64.NormalReturn (decoderContext a k s d) t) (mem : t.mem = Quic.Vget.RISCV64.referenceMemory (decoderContext a k s d)) :
    t.regs.get? .x10 = some (decodedStatus wire) ∧
    t.mem = decodedMemory wire s.mem (fun w v =>
      let ptr := a.physical (arg .linuxRV a.b 16)
      (patchWord (patchWord s ptr w) (relativeAddress ptr 8) v).mem) := by
  have size : Quic.Vget.RISCV64.available (decoderContext a k s d) = count wire := h.size
  have data : Stores (Quic.Vget.RISCV64.readByte (decoderContext a k s d))
      (decoderContext a k s d).input (window wire) := h.data
  constructor
  · rw [ret.2.1,decoderStatus data size]
  · rw [mem,Quic.Vget.RISCV64.referenceMemory,decoderMemory data size]
    rfl

end Quic.TPRead.RISCV64
