import Expected.QuicOnCloseLayout
import Expected.QuicConnCloseBaseline

namespace Quic.OnClose
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile)
open Quic.Lookup (atByte)
open Quic.PTOPeriodUncapped (apart extent)
variable {p : Profile}

/-- The additional linked code is reserved by the loader for the whole
    invocation, including any nested stack use. -/
structure Text (c : Data p) (a : Address) (n : Nat) : Prop where
  valid : (Region.mk a n).Valid
  stack : (Region.mk a n).Disjoint c.depth
  localStack : (Region.mk a n).Disjoint c.stack
  ram : (Region.mk a n).Disjoint c.d.b.ram
  event : (Region.mk a n).Disjoint c.input
  exec : ∀ i < n, c.d.w.executable (atByte a i)
  shared : ∀ pair ∈ c.d.w.concurrent, pair.2 = true → pair.1.Disjoint ⟨a,n⟩

def Data.reason (c : Data p) := c.d.b.output
def Data.closeSP (c : Data p) := c.base - BitVec.ofNat 64 p.stack

/-- The table belongs to the portable node layout and cannot alias its clock. -/
structure Node (d : Data p) : Prop where
  clock : (Region.mk d.clock 8).Valid ∧ d.d.b.ram.base.toNat ≤ d.clock.toNat ∧
    d.clock.toNat + 8 ≤ d.d.b.ram.base.toNat + d.d.b.ram.size
  clockAligned : d.clock.toNat % 8 = 0
  separate : d.active → apart d.conn 2520 d.clock 8

def Data.publicClose (c : Data p) : ConnClose.Registered.Public :=
  ⟨c.close.base,⟨c.close.timer,c.conn,c.clock,c.closeSP,c.close.returnPC,c.now,
    ⟨2,c.selected.smooth,c.selected.variance,c.selected.delay,0⟩⟩,c.codeWord,c.reason,
    c.selected.state,decide (c.selected.reason = 0)⟩

structure Arguments (d : Data p) (read : Address → Address) : Prop where
  state : read (d.conn + 8) = d.selected.state
  flags : read (d.conn + 72) = d.selected.flags ||| 1024
  prior : read (d.conn + 88) = d.selected.reason
  error : read d.codeWord = d.error
  reason : read d.reason = 1
  clock : read d.clock = d.now
  smooth : read (d.conn + 0x8e0) = d.selected.smooth
  variance : read (d.conn + 0x8e8) = d.selected.variance
  delay : read (d.conn + 0x830) = d.selected.delay

end Quic.OnClose
