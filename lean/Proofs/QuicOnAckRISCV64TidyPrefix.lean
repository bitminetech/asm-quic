import Proofs.QuicOnAckRISCV64TidyEntry
import Expected.QuicOnAckRISCV64TidyEnv

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {origin : RAMMachine}
open Quic.DetectLoss.Registered (Ring)
variable  {n : Nat} {slots : List (Nat × Address)} {t : RAMMachine}

open Quic.RingTidy.RISCV64 (Call prefixStage prefixNext ScanFrame ScanScratch scanPC PrefixLoadGrant)
open Quic.DetectLoss.Registered (Ring)

theorem tidyEven (z : TidyEnv a) (i : Nat) (even : i % 2 = 0) :
    Sail.BitVec.access (scanPC (a.b.child .tidy) i) 0 = 0#1 := by
  have align := z.aligned
  apply halfword_aligned_of_toNat
  simp only [scanPC,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem tidyHeader (e : Loaded l a) {j : Nat} (room : j+8 ≤ 2520) (al : j%8 = 0) :
    canRead a.b (a.b.connection + BitVec.ofNat 64 j) 8 ∧
    canWrite a.b (a.b.connection + BitVec.ofNat 64 j) 8 := by
  have g := e.geometry
  have hit := g.connHit (d := j) (n := 8) room (by decide)
  have eq := g.connAligned room al
  exact ⟨⟨by decide,eq,.inl hit⟩,⟨by decide,eq,.inl hit⟩⟩

theorem tidyRead (e : Loaded l a) (z : TidyEnv a) (f : PlatformFrame a t)
    {pc off : Address} {j : Nat} {lo hi : BitVec 16}
    (eq : t.mem = s.mem) (ip : t.regs.get? .PC = some pc)
    (arg : t.regs.get? .x10 = some (a.b.connection+2200))
    (whereAt : a.b.connection+2200+off = a.b.connection+BitVec.ofNat 64 j)
    (room : j+8 ≤ 2520) (al : j%8 = 0)
    (fetch : InitialFetchGranules (mapping a s) t pc lo hi)
    (even : Sail.BitVec.access pc 0 = 0#1) :
    PrefixLoadGrant (mapping a s) t pc (a.b.connection+2200) off lo hi := by
  have fs := f.stage pc
  have ok := (tidyHeader e room al).1
  rw [← whereAt] at ok
  have read := z.read _ fs _ ok
  have eqm : mapping a (prefixStage t pc) = mapping a s := by
    change mapping a t = mapping a s
    unfold mapping Quic.HeapFree.RISCV64.mappedRead
    rw [eq]
  rw [eqm] at read
  exact ⟨ip,fetch,even,(e.live _ f).2.2.2.2.1,
    xregRead (prefixStage t pc) 10 (validReg _ (by decide)) _ (by change (prefixStage t pc).regs.get? .x10 = some _;unfold prefixStage;rw [read_put_other _ _ _ _ (by decide)];exact arg),
    (e.reads _ fs _ _ ok).2.2.1,(z.mode _ fs).1,(e.live _ fs).2.2.2.1,(z.mode _ fs).2,read,ok.2.1⟩

theorem TidyStart.loads {r : Ring} (h : TidyStart a r n m slots s) (e : Loaded l a) (z : TidyEnv a) :
    let c := tidyCall a s
    PrefixLoadGrant c.mapping c.entry c.base c.metadata 0 0x6110 0x6514 ∧
    PrefixLoadGrant c.mapping c.first (c.base + 2) c.metadata 8 0x6514 0x6918 ∧
    PrefixLoadGrant c.mapping c.second (c.base + 2 + 2) c.metadata 16 0x6918 0xcf11 := by
  intro c
  have fs := h.frame.platform
  have first : PlatformFrame a c.first := fs.advance c.base .x12 c.capacity
    (by simp [platformReg,volatileReg,ScratchRegister])
  have second : PlatformFrame a c.second := first.advance (c.base+2) .x13 c.head
    (by simp [platformReg,volatileReg,ScratchRegister])
  have x1 : c.first.regs.get? .x10 = some (a.b.connection+2200) := by
    simp (disch := decide) only [Call.first,prefixNext,prefixStage,read_put_other]
    exact h.metadata
  have x2 : c.second.regs.get? .x10 = some (a.b.connection+2200) := by
    simp (disch := decide) only [Call.second,prefixNext,prefixStage,read_put_other,x1]
  have add : c.base+2+2 = c.base+4 := by simp [BitVec.add_assoc]
  have ptr : c.metadata = a.b.connection+2200 := h.pointers.1
  rw [ptr]
  refine ⟨?_,?_,?_⟩
  · exact tidyRead e z fs (s := s) (j := 2200) rfl h.pc h.metadata
      (by simp) (by decide) (by decide) (by
        have fetch := z.fetch _ _ fs fs ⟨0,by decide⟩
        change InitialFetchGranules _ _ (a.b.child .tidy + 0#64) 0x6110 0x6514 at fetch
        simpa using fetch) (by
          have hit := tidyEven z 0 (by decide)
          simpa [scanPC] using hit)
  · exact tidyRead e z first (s := s) (j := 2208) rfl (read_put _ _ _) x1
      (by simp [BitVec.add_assoc]) (by decide) (by decide)
      (z.fetch _ _ fs first ⟨1,by decide⟩) (tidyEven z 2 (by decide))
  · exact tidyRead e z second (s := s) (j := 2216) rfl (read_put _ _ _) x2
      (by simp [BitVec.add_assoc]) (by decide) (by decide)
      (by change InitialFetchGranules _ _ (c.base+2+2) _ _;rw [add]
          exact z.fetch _ _ fs second ⟨2,by decide⟩)
      (by change Sail.BitVec.access (c.base+2+2) 0 = 0#1;rw [add];exact tidyEven z 4 (by decide))

end Quic.OnAck.RISCV64
