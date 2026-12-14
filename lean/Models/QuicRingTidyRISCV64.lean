import Models.RISCV64StableRAM

noncomputable section
namespace Quic.RingTidy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

abbrev r : BitVec 5 → regidx := .Regidx
abbrev cr : BitVec 3 → cregidx := .Cregidx
def expanded (x : BitVec 3) : regidx := r (8 + x.zeroExtend 5)

inductive SiteBytes where
  | compressed (halfword : BitVec 16)
  | base (word : BitVec 32)

def SiteBytes.length : SiteBytes → Nat
  | .compressed _ => 2
  | .base _ => 4

def SiteBytes.bytes (e : SiteBytes) : List UInt8 :=
  let word := match e with
    | .compressed halfword => halfword.toNat
    | .base instruction => instruction.toNat
  (List.range e.length).map (fun i => UInt8.ofNat (word >>> (8 * i)))

def SiteBytes.decode : SiteBytes → SailM instruction
  | .compressed h => encdec_compressed_backwards h
  | .base w => encdec_backwards w

def sites : List (SiteBytes × instruction) :=
  [⟨.compressed 0x6110, .C_LD (0, cr 2, cr 4)⟩,
   ⟨.compressed 0x6514, .C_LD (1, cr 2, cr 5)⟩,
   ⟨.compressed 0x6918, .C_LD (2, cr 2, cr 6)⟩,
   ⟨.compressed 0xcf11, .C_BEQZ (14, cr 6)⟩,
   ⟨.base 0x00769793, .SHIFTIOP (7, r 13, r 15, .SLLI)⟩,
   ⟨.compressed 0x97ae, .C_ADD (r 15, r 11)⟩,
   ⟨.compressed 0x6b9c, .C_LD (2, cr 7, cr 7)⟩,
   ⟨.compressed 0x83e1, .C_SRLI (24, cr 7)⟩,
   ⟨.compressed 0x8b85, .C_ANDI (1, cr 7)⟩,
   ⟨.compressed 0xe799, .C_BNEZ (7, cr 7)⟩,
   ⟨.compressed 0x177d, .C_ADDI (-1, r 14)⟩,
   ⟨.compressed 0x0685, .C_ADDI (1, r 13)⟩,
   ⟨.base 0xfec696e3, .BTYPE (-20, r 12, r 13, .BNE)⟩,
   ⟨.compressed 0x4681, .C_LI (0, r 13)⟩,
   ⟨.compressed 0xb7dd, .C_J (-13)⟩,
   ⟨.compressed 0xe514, .C_SD (1, cr 2, cr 5)⟩,
   ⟨.compressed 0xe918, .C_SD (2, cr 2, cr 6)⟩,
   ⟨.compressed 0x4501, .C_LI (0, r 10)⟩,
   ⟨.compressed 0x8082, .C_JR (r 1)⟩]

def offsets : List Nat := [0, 2, 4, 6, 8, 12, 14, 16, 18, 20, 22, 24, 26, 30, 32, 34, 36, 38, 40]
def byteImage : List UInt8 := sites.flatMap (fun x => x.1.bytes)

def SiteBytes.low : SiteBytes → BitVec 16
  | .compressed h => h
  | .base w => w.extractLsb' 0 16

def SiteBytes.high : SiteBytes → BitVec 16
  | .compressed _ => 0
  | .base w => w.extractLsb' 16 16

def SiteBytes.nextHalf (site next : SiteBytes) : BitVec 16 :=
  match site with
  | .compressed _ => next.low
  | .base _ => site.high

def SiteBytes.fetchResult : SiteBytes → FetchResult
  | .compressed h => .F_RVC h
  | .base w => .F_Base w

def siteHigh (i : Fin sites.length) : BitVec 16 :=
  let following := (sites[i.val + 1]?).map Prod.fst |>.getD (.compressed 0x0013)
  sites[i.val].1.nextHalf following

end Quic.RingTidy.RISCV64
