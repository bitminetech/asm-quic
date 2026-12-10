import Expected.QuicHpMaskRISCV64Memory

noncomputable section
namespace Quic.HpMask.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

/-- The eight-byte little-endian physical RAM patch from the word RAM model. -/
def patchWord (s : RAMMachine) (physical value : Address) : RAMMachine :=
  (List.range 8).foldl
    (fun m i => patchRAM m (physical + BitVec.ofNat 64 i)
      ((value >>> (8 * i)).setWidth 8)) s

def copyLoadLo : Site := ⟨78, .compressed 0x72ca, .C_LDSP (22, .Regidx 5)⟩
def copyLoadHi : Site := ⟨80, .compressed 0x736a, .C_LDSP (23, .Regidx 6)⟩
def copyStoreLo : Site := ⟨82, .base 0x00593023, .STORE (0, .Regidx 5, .Regidx 18, 8)⟩
def copyStoreHi : Site := ⟨86, .base 0x00693423, .STORE (8, .Regidx 6, .Regidx 18, 8)⟩

def loaded (base : Address) (site : Site) (s : RAMMachine)
    (dst : Register) (word : RegisterType dst) : RAMMachine :=
  put (put (staged base site s) dst word) .PC (fallthrough base site)

def stored (base : Address) (site : Site) (s : RAMMachine)
    (physical word : Address) : RAMMachine :=
  put (patchWord (staged base site s) physical word) .PC (fallthrough base site)

structure CopyReady (base : Address) (s : RAMMachine)
    (physicalLo physicalHi lo hi : Address) : Prop where
  liveLo : LiveSite base copyLoadLo s
  readLo : (vmem_read (.Regidx 2) 176 8 (.Load .Data) false false false).run
    (staged base copyLoadLo s) = .ok (.Ok lo) (staged base copyLoadLo s)
  liveHi : LiveSite base copyLoadHi (loaded base copyLoadLo s .x5 lo)
  readHi : let stage := staged base copyLoadHi (loaded base copyLoadLo s .x5 lo)
           (vmem_read (.Regidx 2) 184 8 (.Load .Data) false false false).run stage =
             .ok (.Ok hi) stage
  liveWriteLo : LiveSite base copyStoreLo
    (loaded base copyLoadHi (loaded base copyLoadLo s .x5 lo) .x6 hi)
  writeLo : let stage := staged base copyStoreLo
                (loaded base copyLoadHi (loaded base copyLoadLo s .x5 lo) .x6 hi)
            (vmem_write (.Regidx 18) 0 8 lo (.Store .Data) false false false).run stage =
              .ok (.Ok true) (patchWord stage physicalLo lo)
  liveWriteHi : LiveSite base copyStoreHi
    (stored base copyStoreLo (loaded base copyLoadHi (loaded base copyLoadLo s .x5 lo) .x6 hi) physicalLo lo)
  writeHi : let stage := staged base copyStoreHi
                (stored base copyStoreLo (loaded base copyLoadHi (loaded base copyLoadLo s .x5 lo) .x6 hi) physicalLo lo)
            (vmem_write (.Regidx 18) 8 8 hi (.Store .Data) false false false).run stage =
              .ok (.Ok true) (patchWord stage physicalHi hi)

def copyState (base : Address) (s : RAMMachine) (physicalLo physicalHi lo hi : Address) :
    RAMMachine :=
  stored base copyStoreHi
    (stored base copyStoreLo (loaded base copyLoadHi (loaded base copyLoadLo s .x5 lo) .x6 hi)
      physicalLo lo) physicalHi hi

def CopyExpected : Prop :=
  ∀ base s physicalLo physicalHi lo hi,
    CopyReady base s physicalLo physicalHi lo hi →
    Replay base s 4 (copyState base s physicalLo physicalHi lo hi)

end Quic.HpMask.RISCV64
