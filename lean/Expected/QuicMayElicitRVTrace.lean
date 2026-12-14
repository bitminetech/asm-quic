import Expected.QuicMayElicitRVMiddle
import Expected.QuicMayElicitContract

noncomputable section
namespace Quic.MayElicit.RVImage

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.Put24.Contract Resources Contract

def key (low conn packet space needs out ret : Address) : Key :=
  ⟨fun
    | .gate => (coordinates .linuxRV).gate
    | .ring => (coordinates .linuxRV).ring
    | .stack => low
    | .conn => conn
    | .packet => packet
    | .space => space
    | .needs => needs
    | .output => out,
    ret⟩

def gateKey (a : Args) := key (stack a) a.conn a.packet a.space a.needs a.out a.ra

def resumeKey (m : Resume) := key m.sp (spill m 0) (spill m 8) (spill m 16)
  (spill m 24) (spill m 32) (spill m 48)

def expectedBlock (k : Key) (rows : List Row) : Observations :=
  rows.map fun row => some ((row.spans .linuxRV .gate).map (Span.event k))

/-- Observe the pre-retirement register file of each linked site. X31
contains the first addend of the two long-displacement connection loads.
The fetched execution proof checks the fields of each decoded operand. -/
def operand (s : RAMMachine) (off : Nat) : Option (List Event) :=
  let mem (mode : Access) (base : Option Address) (d : Address) :=
    base.map fun b => [Event.mk mode (b + d) 8]
  match off with
  | 2 => mem .write (s.regs.get? .x2) 48
  | 4 => mem .write (s.regs.get? .x2) 0
  | 6 => mem .write (s.regs.get? .x2) 8
  | 8 => mem .write (s.regs.get? .x2) 16
  | 10 => mem .write (s.regs.get? .x2) 24
  | 12 => mem .write (s.regs.get? .x2) 32
  | 20 => mem .read (s.regs.get? .x2) 0
  | 22 => mem .read (s.regs.get? .x2) 8
  | 24 => mem .read (s.regs.get? .x2) 16
  | 26 => mem .read (s.regs.get? .x2) 24
  | 28 => mem .read (s.regs.get? .x2) 32
  | 30 => mem .read (s.regs.get? .x11) 8
  | 38 => mem .read (s.regs.get? .x13) 0
  | 50 => mem .read (s.regs.get? .x11) 0
  | 58 => mem .read (s.regs.get? .x12) 0
  | 78 => mem .read (s.regs.get? .x31) 177
  | 86 => mem .read (s.regs.get? .x31) 185
  | 118 => mem .read (s.regs.get? .x2) 40
  | 124 => mem .write (s.regs.get? .x14) 0
  | 130 => mem .read (s.regs.get? .x2) 48
  | _ => some []

def sample (run : Nat → SailM Bool) (start : RAMMachine) (n : Nat) (site : Site) :
    Option (List Event) :=
  match (run n).run start with
  | .ok true s => do
    let pc ← s.regs.get? .PC
    let data ← operand s site.offset
    if pc.toNat % 4 = 0 then return ⟨.fetch, pc, 4⟩ :: data
    else if site.encoding.bytes.length = 4 then
      return ⟨.fetch, pc, 2⟩ :: ⟨.fetch, pc + 2, 2⟩ :: data
    else return ⟨.fetch, pc, 2⟩ :: data
  | _ => none

def prefixObs (a : Args) : Observations :=
  (sites.take 9).zipIdx.map fun (site, i) => sample prefixSteps a.initial i site

def suffixObs (s : RAMMachine) : Observations :=
  (sites.drop 9).zipIdx.map fun (site, i) => sample suffixSteps s i site

end Quic.MayElicit.RVImage
