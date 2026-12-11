import Expected.QuicConnOutput

namespace Quic.ConnOutput

/-- Model the tests of the successful empty-datagram path in the sender. -/
def emptyUnderused (prior : Bool) (c : Credit) (o : Opportunity) (e : EmptyBuild) : Bool :=
  if c.blocked || !o.actionRoom || !o.keysAndActive || !o.ringRoom then prior
  else if o.inFlight < o.window then
    if e.app || e.crypto || e.probe then o.ordinary && prior else true
  else false

end Quic.ConnOutput
