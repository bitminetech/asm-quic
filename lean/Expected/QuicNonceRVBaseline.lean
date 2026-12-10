import Expected.QuicNonceContract
import Requirements.QuicNonceRISCV64

noncomputable section

namespace Quic.Nonce.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.Put24.Contract Registered

/-- The last word fetch includes the first half of the linked NOP. -/
def fetchImage : List UInt8 := bytes ++ [0x13,0x00]

/-- Fetch widths from the reviewed Sail decoder rule and the linked encoding.
The linked entry is word-aligned, so offsets determine word alignment. -/
def decodedFetchSites : List (Nat × Nat) :=
  traceOffsets.flatMap fun offset =>
    if offset % 4 = 0 then [(offset,4)]
    else if (halfword offset).toNat % 4 = 3 then [(offset,2),(offset+2,2)]
    else [(offset,2)]

structure LoadedEntry (load : Load .linuxRV) (c : Context) : Prop where
  atEntry : c.p.pc = load.actualEntry
  entryAligned : c.p.pc.toNat % 4 = 0
  executableExtent : (Baseline.Region.mk c.p.pc 60).Valid
  paddingExecutable : c.mapping.executable (c.p.pc + 58) ∧ c.mapping.executable (c.p.pc + 59)
  padding : highHalf c.mapping c.p.pc 56 = 0x0013
  protectedPadding : (Baseline.Region.mk c.p.output 16).Disjoint ⟨c.p.pc + 58,2⟩
  link : c.p.target = load.actualCall + 4
  callExtent : (Baseline.Region.mk load.actualCall 6).Valid
  executableCall : ∀ i, i < 6 → c.mapping.executable (load.actualCall + BitVec.ofNat 64 i)
  protectedCall : (Baseline.Region.mk c.p.output 16).Disjoint ⟨load.actualCall,6⟩

def publicKey (load : Load .linuxRV) (c : Context) : Key :=
  ⟨load.actualEntry,c.p.keys,c.p.number,c.p.output,c.p.stack,load.actualCall + 4⟩

def registered : Machine .linuxRV where
  State := Context
  Result := RAMMachine
  image := fetchImage
  admitted := LoadedEntry
  key := publicKey
  fetched := fun _ c t => (retireSteps 82).run c.p.entry = .ok true t
  observed := fun load c => decodedFetchSites = fetchSites .linuxRV ∧ AccessTrace c ∧
    (traceOffsets.zipIdx |>.map fun (_, n) => pcAfter c n) =
      (Registered.trace .linuxRV (publicKey load c)).map (fun (pc,_,_) => some pc)
  iv := iv
  number := number
  output := fun c t i => t.mem[(c.p.physical + BitVec.ofNat 64 i.val).toNat]?
  frame := fun c t => ∀ a, (∀ i, i < 16 → a ≠ (c.p.physical + BitVec.ofNat 64 i).toNat) →
    t.mem[a]? = c.p.entry.mem[a]?
  status := fun t => t.regs.get? .x10
  returned := fun load c t =>
    t.regs.get? .PC = some (load.actualCall + 4) ∧ ControlsAgree c.p.entry t

def LinuxExpected : Prop := Baseline.Equal registered.Requirements

end Quic.Nonce.RISCV64
