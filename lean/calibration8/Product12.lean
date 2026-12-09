import FixtureData
import FixtureTactic
open TwoBasisV2
namespace ActualV2
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem strictProduct12 : checkLeafB2 p b12 prices12=true := by
  useFuelSort
  rfl
end ActualV2
